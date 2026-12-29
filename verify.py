#!/usr/bin/env python3
"""Deterministic finite checks for exact weighted APSP in CONGEST."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from math import comb, inf as INF

STAT = Counter()


def check(ok, info="invariant failed"):
    if not ok:
        raise AssertionError(info)


def und(a, b):
    return min(a, b), max(a, b)


def subsets(vertices):
    order = sorted(vertices)
    for k in range(len(order) + 1):
        for group in combinations(order, k):
            yield frozenset(group)


def cut(cap, side):
    return sum(w for (u, v), w in cap.items() if (u in side) != (v in side))


def induced(graph, vertices):
    return {(u, v): w for (u, v), w in graph.items()
            if u in vertices and v in vertices}


def components(vertices, links):
    adj = defaultdict(set)
    for u, v in links:
        adj[u].add(v)
        adj[v].add(u)
    rest = set(vertices)
    while rest:
        src = min(rest)
        part, stack = {src}, [src]
        rest.remove(src)
        while stack:
            x = stack.pop()
            new = adj[x] & rest
            stack.extend(sorted(new))
            part.update(new)
            rest.difference_update(new)
        yield frozenset(part)


def floyd(vertices, arcs):
    dist = {(i, j): (0 if i == j else arcs.get((i, j), INF))
            for i in vertices for j in vertices}
    for k in sorted(vertices):
        for i in vertices:
            if dist[i, k] < INF:
                for j in vertices:
                    if dist[k, j] == INF:
                        continue
                    dist[i, j] = min(dist[i, j], dist[i, k] + dist[k, j])
    return dist


def bf(vertices, arcs, s, hops):
    row = {v: 0 if v == s else INF for v in vertices}
    for _ in range(hops):
        old = dict(row)
        for (u, v), w in arcs.items():
            if old[u] == INF:
                continue
            row[v] = min(row[v], old[u] + w)
    return row


def canonical_path(s, t, arcs, dist):
    if dist[s, t] == INF:
        return ()
    result = [s]
    while result[-1] != t:
        u = result[-1]
        v = min(y for (x, y), w in arcs.items()
                if x == u and dist[y, t] != INF and w + dist[y, t] == dist[u, t])
        check(v not in result)
        result.append(v)
    return tuple(result)


def partition(vertices, capacity):
    """Exhaustively find exactly the centroid-star cut certificates used in Lemma 5."""
    cuts = {x: cut(capacity, x) for x in subsets(vertices)}
    for r in sorted(vertices):
        rest = vertices - {r}
        lam = {x: min(c for s, c in cuts.items() if x in s and r not in s)
               for x in rest}
        eligible = []
        for s, c in cuts.items():
            if r in s or 2 * len(s) > len(vertices):
                continue
            witnesses = [x for x in sorted(s) if lam[x] == c]
            if witnesses:
                eligible.append((s, witnesses[0]))
        eligible.sort(key=lambda z: -len(z[0]))

        def get(rem):
            if not rem:
                return []
            for piece, endpoint in eligible:
                if min(rem) in piece and piece <= rem:
                    tail = get(rem - piece)
                    if tail is not None:
                        return [(piece, endpoint)] + tail
            return None

        answer = get(rest)
        if answer is not None:
            return r, answer
    raise AssertionError("no balanced fundamental cuts")


def subset_hitting(items, sets, size):
    for proposed in combinations(sorted(items), size):
        if all(set(proposed) & x for x in sets):
            return set(proposed)
    return None


def filter_jobs(vertices, arcs, queries, centers, M, D):
    """Simulate synchronous jobs. Small thresholds force multiple filter levels."""
    vertices = sorted(vertices)
    outgoing = defaultdict(list)
    for u, v in sorted(arcs):
        outgoing[u].append(v)
    score = {(a, v, b): (INF if M[a][b] == INF or D[b, v] == INF
                         else M[a][b] + D[b, v])
             for a in queries for v in vertices for b in centers}
    levels = [set(centers)]
    bounds = []
    while levels[-1]:
        items = levels[-1]
        m = len(items)
        # Use a valid small-instance threshold in place of the asymptotic K.
        for k in range(2, m + 2):
            lists = []
            if k <= m:
                for a in queries:
                    for v in vertices:
                        order = sorted(items, key=lambda b: (score[a, v, b], b))
                        lists.append(set(order[:k]))
            nxt = subset_hitting(items, lists, m // 2)
            if nxt is not None:
                bounds.append(k)
                levels.append(nxt)
                break
    held = {(a, v): INF for a in queries for v in vertices}
    for j in reversed(range(len(bounds))):
        cur = levels[j]
        for a in sorted(queries):
            sends = Counter()
            inbox = {b: [b] for b in cur if M[a][b] < INF}
            for _ in range(len(vertices) + 1):
                nxt = defaultdict(list)
                for v, options in inbox.items():
                    best, b = min((score[a, v, b], b) for b in options)
                    if best < held[a, v]:
                        held[a, v] = best
                        sends[v] += 1
                        for y in outgoing[v]:
                            nxt[y].append(b)
                inbox = nxt
            for v in vertices:
                check(held[a, v] == min(score[a, v, b] for b in cur))
                check(sends[v] < bounds[j])
                STAT["filter_states"] += 1
                STAT["max_sends"] = max(STAT["max_sends"], sends[v])
    return held


def planned_apsp(vertices, arcs, fine):
    """Test Lemma 6 with exact local search for small landmark sets."""
    p = len(vertices)
    if not fine:
        return {(s, v): d for s in vertices
                for v, d in bf(vertices, arcs, s, p - 1).items()}
    ref = floyd(vertices, arcs)
    paths = [canonical_path(u, v, arcs, ref) for u in vertices for v in vertices]
    L = (p - 1).bit_length()
    groups = [set(vertices)]
    for j in range(1, L + 1):
        h = 1 << j
        lists = [set(path[:h]) for path in paths if len(path) > h]
        for size in range(p + 1):
            chosen = subset_hitting(vertices, lists, size)
            if chosen is not None:
                groups.append(chosen)
                break
    groups.append(set())
    answers = {}
    for i in reversed(range(L + 1)):
        A, B = groups[i], groups[i + 1]
        m = {a: bf(vertices, arcs, a, 2 << i) for a in A}
        y = filter_jobs(vertices, arcs, A, B, m, answers)
        for a in A:
            for v in vertices:
                answers[a, v] = min(m[a][v], y[a, v])
                check(answers[a, v] == ref[a, v])
    check(answers == ref)
    STAT["plans"] += 1
    return answers


def recurse(vertices, links, arcs, salt, fine=False):
    if len(vertices) == 1:
        v = min(vertices)
        return {(v, v): 0}
    # Capacities in quarters. Try deleting edges as well as reweighting them.
    cap = {e: 2 + (salt + 2 * e[0] + e[1]) % 3 for e in links}
    if fine:
        cap = {e: 4 for e in links}
        for e in sorted(links):
            w = cap.pop(e)
            if any(cut(cap, s) < 2 * cut(links, s) for s in subsets(vertices)):
                cap[e] = w
            else:
                STAT["omitted_links"] += 1
    r, pieces = partition(vertices, cap)
    child = {(i, j): (0 if i == j else INF) for i in vertices for j in vertices}
    blocks = {r: frozenset([r])}
    portals = {}
    records = {v: set() for v in vertices}
    for C, _ in pieces:
        for v in C:
            blocks[v] = C
        portals[C] = {x for e in links for x in e
                      if x in C and not set(e) <= C}
        graph = induced(links, C)
        for part in components(C, graph):
            child.update(recurse(part, induced(graph, part),
                                 induced(arcs, part), salt + 1, fine))
    for u, v in arcs:
        if blocks[u] != blocks[v]:
            records[u].add((u, v))
    for C, _ in pieces:
        inside = induced(arcs, C)
        for v in C:
            for b in portals[C] - {v}:
                if child[v, b] != INF:
                    z = min(u for (x, u), w in inside.items()
                            if x == v and child[u, b] != INF
                            and child[v, b] == w + child[u, b])
                    records[v].add((v, z))
                if child[b, v] != INF:
                    z = min(u for (u, x), w in inside.items()
                            if x == v and child[b, u] != INF
                            and child[b, v] == child[b, u] + w)
                    records[v].add((z, v))
    for s in subsets(vertices - {r}):
        d = cut(links, s)
        for C, x in pieces:
            X = C & s
            q = sum(1 for e in links if set(e) & X and not set(e) <= C)
            check(q <= (2 if x in s else 4) * d)
            for v in X:
                check(len(records[v]) <= 4 * q + 2 * d <= 18 * d)
                STAT["vertex_cut_checks"] += 1
        check(sum(len(records[v]) for v in s) <= 9 * len(vertices) * cut(cap, s))
    J = {edge: arcs[edge] for row in records.values() for edge in row}
    STAT["pruned_arcs"] += len(arcs) - len(J)
    if fine:
        counts = {v: len(records[v]) for v in vertices}
        counts[r] = -sum(counts[v] for v in vertices if v != r)
        route_test(vertices, links, counts, r)
    ans = planned_apsp(vertices, J, fine)
    for key in ans:
        ans[key] = min(child[key], ans[key])
    check(ans == floyd(vertices, arcs), (vertices, links, arcs, pieces))
    STAT["merges"] += 1
    return ans


def divergence(vertices, signed):
    a = dict.fromkeys(vertices, 0)
    for (u, v), f in signed.items():
        a[u] += f
        a[v] -= f
    return a


def integral_flow(vertices, cap, a):
    """Integral transshipment by augmenting paths with signed residual capacities."""
    check(sum(a.values()) == 0)
    adj = defaultdict(set)
    for u, v in cap:
        adj[u].add(v)
        adj[v].add(u)
    todo = dict(a)
    f = dict.fromkeys(cap, 0)
    while max(todo.values()) > 0:
        s = min(v for v in vertices if todo[v] > 0)
        parent = {s: None}
        queue = deque([s])
        while queue:
            t = queue.popleft()
            if todo[t] < 0:
                break
            for v in sorted(adj[t]):
                e = und(t, v)
                if v not in parent and (1 if t < v else -1) * f[e] < cap[e]:
                    parent[v] = t
                    queue.append(v)
        check(todo[t] < 0, "infeasible flow")
        amt = min(todo[s], -todo[t])
        edges = []
        y = t
        while y != s:
            x = parent[y]
            e = und(x, y)
            sig = 1 if x < y else -1
            edges.append((e, sig))
            amt = min(amt, cap[e] - sig * f[e])
            y = x
        for e, sig in edges:
            f[e] += amt * sig
        todo[s] -= amt
        todo[t] += amt
    check(divergence(vertices, f) == a)
    check(all(abs(f[e]) <= cap[e] for e in cap))
    return f


def orientation(edges):
    """Orient paired trails, including circuits. Adjacent odd ends stay unpaired."""
    adj = defaultdict(list)
    for e in sorted(edges):
        for v in e:
            adj[v].append(e)
    pair, starts, done = {}, [], {}
    for v, group in sorted(adj.items()):
        if len(group) % 2:
            starts.append((v, group.pop()))
        for e, g in zip(group[::2], group[1::2]):
            pair[v, e] = g
            pair[v, g] = e
    for v, e in starts + [(e[0], e) for e in sorted(edges)]:
        while e is not None and e not in done:
            done[e] = 1 if v == e[0] else -1
            v = sum(e) - v
            e = pair.get((v, e))
    check(set(done) == set(edges))
    check(all(abs(x) <= 1 for x in divergence(adj, done).values()))
    return done


def rounded(vertices, f, B):
    before = divergence(vertices, f)
    check(all(x % B == 0 for x in before.values()))
    while B > 1:
        z = orientation([e for e in f if f[e] % 2])
        STAT["odd_roundings"] += len(z)
        check(not any(divergence(vertices, z).values()))
        f = {e: (x + z.get(e, 0)) // 2 for e, x in f.items()}
        B //= 2
    return f


def split(vertices, f, sink):
    if all(abs(x) <= 1 for x in f.values()):
        yield f
        return
    z = orientation([e for e in f if f[e] % 2])
    b = divergence(vertices, f)
    for sign in [-1, 1]:
        g = {e: (x + sign * z.get(e, 0)) // 2 for e, x in f.items()}
        a = divergence(vertices, g)
        for v in vertices:
            check(a[v] in (b[v] // 2, (b[v] + 1) // 2))
            check(a[v] >= 0 if v != sink else a[v] <= 0)
        yield from split(vertices, g, sink)


def unit_paths(vertices, f, sink):
    incoming, outgoing = defaultdict(list), defaultdict(list)
    for e, x in sorted(f.items()):
        if x:
            u, v = e if x > 0 else e[::-1]
            incoming[v].append(u)
            outgoing[u].append(v)
    follow, starts = {}, []
    for v in vertices:
        for x, y in zip(incoming[v], outgoing[v]):
            follow[x, v] = y
        for w in outgoing[v][len(incoming[v]):]:
            starts.append((v, w))
    used = set()
    for edge in starts:
        walk = list(edge)
        x, y = edge
        while True:
            check((x, y) not in used)
            used.add((x, y))
            if (x, y) not in follow:
                break
            x, y = y, follow[x, y]
            walk.append(y)
        check(y == sink)
        yield walk


def route_test(vertices, links, counts, r):
    """Build a merge tree, compress cuts conservatively and lift local flows."""
    B = 64
    M = max(2, sum(max(x, 0) for x in counts.values()))
    cuts = list(subsets(vertices))

    def tree(edges):
        if len(edges) == 1:
            return {edges[0]: B}, None
        k = len(edges) // 2
        left, right = tree(edges[:k]), tree(edges[k:])
        old = dict(left[0])
        old.update(right[0])
        # Tiny test summaries only. Check the required invariant by enumeration.
        light = {e: max(1, w - 2) for e, w in old.items()}
        for e in sorted(light):
            w = light.pop(e)
            if any(2 * cut(light, s) < B * cut({x: 1 for x in edges}, s)
                   or cut(light, s) > cut(old, s) for s in cuts):
                light[e] = w
            else:
                STAT["lift_omissions"] += 1
        if any(2 * cut(light, s) < B * cut({x: 1 for x in edges}, s)
               or cut(light, s) > cut(old, s) for s in cuts):
            light = old
        return light, (left, right)

    def lift(node, a):
        cap, children = node
        if children is None:
            return integral_flow(vertices, {e: M * w for e, w in cap.items()}, a)
        left, right = children
        both = {**left[0], **right[0]}
        unionflow = integral_flow(vertices, {e: M * w for e, w in both.items()}, a)
        result = {}
        for child in children:
            d = divergence(vertices, {e: unionflow[e] for e in child[0]})
            result.update(lift(child, d))
        check(divergence(vertices, result) == a)
        return result

    root = tree(sorted(links))
    a = {v: B * x for v, x in counts.items()}
    # Use a sufficient capacity also on a summary retaining just half each cut.
    M *= 2
    rootflow = integral_flow(vertices, {e: w * M for e, w in root[0].items()}, a)
    f = lift(root, divergence(vertices, rootflow))
    # Add one fractional circulation to exercise rounding even on integral lifts.
    for x, y, z in combinations(sorted(vertices), 3):
        if {(x, y), (y, z), (x, z)} <= set(f):
            f[x, y] += 1
            f[y, z] += 1
            f[x, z] -= 1
            break
    g = rounded(vertices, f, B)
    check(divergence(vertices, g) == counts)
    check(max(map(abs, g.values())) <= M)
    sent = Counter()
    total = dict.fromkeys(links, 0)
    for unit in split(vertices, g, r):
        for e, x in unit.items():
            total[e] += x
        for path in unit_paths(vertices, unit, r):
            sent[path[0]] += 1
            STAT["routed_packets"] += 1
    check(total == g)
    check(all(sent[x] == counts[x] for x in vertices if x != r))
    STAT["flow_calls"] += 1


def trim(walk):
    """Exercise the dyadic deletion rule on a block with repeated visits."""
    positions = defaultdict(list)
    for i, v in enumerate(walk):
        positions[v].append(i)
    selected = {}
    for group in positions.values():
        for i, j in combinations(group, 2):
            scale = (i ^ j).bit_length()
            key = scale, i >> scale
            selected[key] = max(selected.get(key, (0, 0, 0)), (j - i, i, j))
    length = len(walk) - 1
    check(2 * sum(item[0] for item in selected.values())
          >= length - len(positions) + 1)
    totals = Counter()
    for (scale, _), (span, i, j) in selected.items():
        totals[scale] += span
    best = max(totals, key=totals.get)
    intervals = sorted((i, j) for (s, _), (_, i, j) in selected.items() if s == best)
    cursor = 0
    marked = []
    for i, j in intervals:
        check(cursor <= i < j and walk[i] == walk[j])
        marked.extend(walk[cursor:i])
        cursor = j
    marked.extend(walk[cursor:])
    check(len(walk) - len(marked) == totals[best])
    check((marked[0], marked[-1]) == (walk[0], walk[-1]))
    STAT["shortened_blocks"] += 1
    return marked


def block_lengths(length, n):
    """Coarsen a path by maximal matchings on consecutive small blocks."""
    sizes = [1] * length
    while True:
        pairs = [i for i in range(len(sizes) - 1)
                 if max(sizes[i:i + 2]) < 4 * n]
        if not pairs:
            break
        # Matching order is immaterial to the bound. Vary it with the pass.
        matched = set()
        for i in sorted(pairs, key=lambda j: (17 * j + len(sizes)) % 43):
            if i - 1 not in matched and i + 1 not in matched:
                matched.add(i)
        check(len(pairs) <= 3 * len(matched))
        sizes = [x + sizes[i + 1] if i in matched else x
                 for i, x in enumerate(sizes) if i - 1 not in matched]
        check(max(sizes) < 8 * n and sum(sizes) == length)
        STAT["block_matchings"] += 1
    check(len(sizes) == 1 or 3 * sum(x for x in sizes if x >= 4 * n) >= length)
    return sizes


def trail_tests():
    for n in [35, 65, 97]:
        # Hierholzer's construction followed by removal of the closing edge.
        adj = [set(range(n)) - {v} for v in range(n)]
        stack, tour = [0], []
        while stack:
            u = stack[-1]
            if not adj[u]:
                tour.append(stack.pop())
            else:
                v = min(adj[u])
                adj[u].remove(v)
                adj[v].remove(u)
                stack.append(v)
        check(len(tour) == comb(n, 2) + 1)
        old = tour[:-1]
        edge_set = set(zip(old, old[1:]))
        check(len(edge_set) == len(old) - 1)
        while len(old) - 1 >= 8 * n:
            new = [old[0]]
            start = 0
            for length in block_lengths(len(old) - 1, n):
                block = old[start:start + length + 1]
                start += length
                if len(block) - 1 >= 4 * n:
                    block = trim(block)
                new.extend(block[1:])
            check(len(new) < len(old))
            check(set(zip(new, new[1:])) <= edge_set)
            check(len(set(zip(new, new[1:]))) == len(new) - 1)
            check((new[0], new[-1]) == (tour[0], tour[-2]))
            old = new


def delay_test():
    # Small prime field analogue of Lemma 1. Count all seed completions exactly.
    p, k = 7, 4
    reservations = [[(job, (job * edge + edge) % 5) for job in range(6)]
                    for edge in range(4)]
    scores = {}
    for coeff in product(range(p), repeat=k):
        shifts = [sum(a * pow(i, j, p) for j, a in enumerate(coeff)) % p
                  for i in range(6)]
        value = 0
        for row in reservations:
            times = Counter(shifts[x] + tick for x, tick in row)
            value += sum(comb(t, k) for t in times.values() if t >= k)
        scores[coeff] = value
    check(0 < sum(scores.values()) < len(scores))
    for j in range(k):
        options = [sum(w for seed, w in scores.items() if seed[j] == x)
                   for x in range(p)]
        chosen = min(range(p), key=options.__getitem__)
        scores = {s: w for s, w in scores.items() if s[j] == chosen}
    check(list(scores.values()) == [0])
    STAT["delay_seeds"] = p**k


def graph_tests():
    for n in range(2, 6):
        vertices = frozenset(range(n))
        pairs = list(combinations(range(n), 2))
        for bits in range(1, 1 << len(pairs)):
            links = {e: 1 for j, e in enumerate(pairs) if bits >> j & 1}
            if len(list(components(vertices, links))) != 1:
                continue
            STAT["connected_graphs"] += 1
            for mode in range(3):
                w = {}
                for j, (u, v) in enumerate(sorted(links)):
                    if mode == 0:
                        w[u, v] = w[v, u] = 0
                    elif mode == 1:
                        w[u, v] = (j + bits + v) % 4
                        w[v, u] = (2 * j + bits + u) % 5
                    else:
                        if (bits + j) % 3 != 0:
                            w[u, v] = (3 * v + bits + j) % 6
                        if (bits + j) % 3 != 1:
                            w[v, u] = (5 * u + bits + j) % 6
                ell = {e: (n + 1) * weight + 1 for e, weight in w.items()}
                ans = recurse(vertices, links, ell, bits + mode,
                              fine=(mode == 1 and (bits % 43 == 0 or n < 4)))
                decoded = {e: d // (n + 1) if d < INF else INF for e, d in ans.items()}
                check(decoded == floyd(vertices, w))
                STAT["weighted_inputs"] += 1
    check(STAT["connected_graphs"] == 1 + 4 + 38 + 728)

    # Single bridges, dense halves, zero ties, missing reverse arcs and large weights.
    for n in [6, 7, 8]:
        vertices = frozenset(range(n))
        for mode in range(3):
            links = {e: 1 for e in combinations(range(n), 2)
                     if mode == 0 or e[1] == e[0] + 1 or
                     (mode == 1 and (e[0] < n // 2) == (e[1] < n // 2))}
            arcs = {(u, v): 1 + (n + 1) * ((u * 17 + v * 101) % 23)**5
                    for u in vertices for v in vertices if und(u, v) in links
                    and (mode != 2 or v > u)}
            recurse(vertices, links, arcs, mode, True)
            planned_apsp(vertices, arcs, True)
            STAT["weighted_inputs"] += 1


def filter_stress():
    vertices = set(range(14))
    arcs = {(i, i + 1): 1 for i in range(13)}
    arcs.update({(i, i - 1): 2 for i in range(1, 14)})
    ref = floyd(vertices, arcs)
    planned_apsp(vertices, arcs, True)
    for k in range(6):
        M = {a: {b: (b * 19 + k * b * a + 3 * a) % 31 for b in vertices}
             for a in range(5)}
        filter_jobs(vertices, arcs, set(M), vertices, M, ref)


def check_signed(V, links, raw, salt, known=None):
    """Check raw distances, the potential, positive encoding and signed decoding."""
    n = len(V)
    expected = floyd(V, raw)
    rows = {(s, v): w for s in V for v, w in bf(V, raw, s, n - 1).items()}
    check(rows == expected)
    if known is not None:
        check(expected == known)
    p = dict.fromkeys(V, 0)
    for _ in range(n):
        prev = p.copy()
        for (u, v), w in raw.items():
            p[v] = min(p[v], prev[u] + w)
    check(all(p[v] == min(expected[u, v] for u in V) for v in V))
    ell = {(u, v): 1 + (n + 1) * (w + p[u] - p[v])
           for (u, v), w in raw.items()}
    check(min(ell.values()) > 0)
    result = recurse(V, links, ell, salt, True)
    got = {(u, v): (INF if x == INF else x // (n + 1) - p[u] + p[v])
           for (u, v), x in result.items()}
    check(got == expected)
    STAT["signed_inputs"] += 1


def signed_test():
    """Generate signed instances by undoing a known feasible potential."""
    n = 7
    V = frozenset(range(n))
    links = {e: 1 for e in combinations(range(n), 2)
             if e[1] - e[0] in (1, 3, 6)}
    for shift in range(n):
        pot = {x: (19 * x + 5 * shift) % 23 for x in V}
        raw = {(u, v): (u * 3 + v + shift) % 4 - pot[u] + pot[v]
               for u, v in product(sorted(V), repeat=2) if und(u, v) in links}
        check(min(raw.values()) < 0)
        check_signed(V, links, raw, shift)

    # Connected physical path, with both arcs directed out of or into its center.
    # The first case has an unreachable tail, the second an infinite second leg.
    # Neither graph has a two-arc walk, so the entire answer is known directly.
    V = frozenset(range(3))
    links = {(0, 1): 1, (1, 2): 1}
    for raw in ({(1, 0): 0, (1, 2): -1}, {(0, 1): -1, (2, 1): 0}):
        known = {(u, v): (0 if u == v else raw.get((u, v), INF))
                 for u, v in product(V, repeat=2)}
        check(known[0, 2] == INF)
        check_signed(V, links, raw, 0, known)
        STAT["signed_unreachable_inputs"] += 1


def main():
    graph_tests()
    signed_test()
    trail_tests()
    delay_test()
    filter_stress()
    for name in ("odd_roundings", "pruned_arcs", "omitted_links", "lift_omissions",
                 "routed_packets", "shortened_blocks", "filter_states"):
        check(STAT[name] > 0, "missing coverage " + name)
    check(STAT["max_sends"] >= 2)
    print("PASS  deterministic finite checks")
    for name in sorted(STAT):
        print("  %-24s %d" % (name, STAT[name]))


if __name__ == "__main__":
    main()
