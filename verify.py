#!/usr/bin/env python3
"""Deterministic finite checks for exact weighted APSP in CONGEST."""
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from fractions import Fraction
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


ZERO = (0, 0)
TOP = (INF, INF)


def labels(arcs):
    return {e: (weight, 1) for e, weight in arcs.items()}


def plus(x, y):
    if x == TOP or y == TOP:
        return TOP
    return x[0] + y[0], x[1] + y[1]


def floyd(vertices, arcs, scalar=False):
    zero, top = (0, INF) if scalar else (ZERO, TOP)
    dist = {(i, j): (zero if i == j else arcs.get((i, j), top))
            for i in vertices for j in vertices}
    for k in sorted(vertices):
        for i in vertices:
            if dist[i, k] == top:
                continue
            for j in vertices:
                if dist[k, j] == top:
                    continue
                a, b = dist[i, k], dist[k, j]
                dist[i, j] = min(dist[i, j], a + b if scalar else plus(a, b))
    return dist


def bf(vertices, arcs, s, hops, scalar=False):
    zero, top = (0, INF) if scalar else (ZERO, TOP)
    row = {v: zero if v == s else top for v in vertices}
    for _ in range(hops):
        old = dict(row)
        for (u, v), w in arcs.items():
            if old[u] != top:
                value = old[u] + w if scalar else plus(old[u], w)
                row[v] = min(row[v], value)
    return row


def canonical_path(s, t, arcs, dist):
    if dist[s, t] == TOP:
        return ()
    result = [s]
    while result[-1] != t:
        u = result[-1]
        v = min(y for (x, y), w in arcs.items()
                if x == u and dist[y, t] != TOP and plus(w, dist[y, t]) == dist[u, t])
        check(v not in result and dist[v, t][1] + 1 == dist[u, t][1])
        result.append(v)
    return tuple(result)


def partition(vertices, capacity):
    """Find balanced branches with the minimum-cut witnesses of Lemma 5."""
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


def filter_jobs(vertices, arcs, queries, centers, M, D, ratio=2):
    """Simulate synchronous jobs. Small thresholds force multiple filter levels."""
    vertices = sorted(vertices)
    outgoing = defaultdict(list)
    for u, v in sorted(arcs):
        outgoing[u].append(v)
    score = {(a, v, b): plus(M[a][b], D[b, v])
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
            nxt = subset_hitting(items, lists, m // ratio)
            if nxt is not None:
                bounds.append(k)
                levels.append(nxt)
                break
    held = {(a, v): TOP for a in queries for v in vertices}
    for j in reversed(range(len(bounds))):
        cur = levels[j]
        for a in sorted(queries):
            sends = Counter()
            inbox = {b: [b] for b in cur if M[a][b] < TOP}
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
        lists = [set(path[:h]) for path in paths if len(path) > h + 1]
        for size in range(p + 1):
            chosen = subset_hitting(vertices, lists, size)
            if chosen is not None:
                groups.append(chosen)
                break
    groups.append(set())
    answers = {}
    for i in reversed(range(L + 1)):
        A, B = groups[i], groups[i + 1]
        m = {a: bf(vertices, arcs, a, min(p, 2 << i)) for a in A}
        y = filter_jobs(vertices, arcs, A, B, m, answers, 2 << (i // 2))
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
        return {(v, v): ZERO}
    # The detailed examples use stored summaries with integer numerators.
    B = 64 if fine else 4
    if fine:
        root = small_tree(vertices, links, B)
        cap = root[0]
    else:
        cap = {e: 2 + (salt + 2 * e[0] + e[1]) % 3 for e in links}
    r, pieces = partition(vertices, cap)
    child = {(i, j): (ZERO if i == j else TOP) for i in vertices for j in vertices}
    blocks = {r: frozenset([r])}
    portals = {}
    records = {v: set() for v in vertices}
    for C, _ in pieces:
        for v in C:
            blocks[v] = C
        portals[C] = {x for e in links for x in e
                      if x in C and not set(e) <= C}
        graph = induced(links, C)
        check(len(list(components(C, graph))) == 1)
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
                if child[v, b] != TOP:
                    z = min(u for (x, u), w in inside.items()
                            if x == v and child[u, b] != TOP
                            and child[v, b] == plus(w, child[u, b]))
                    records[v].add((v, z))
                if child[b, v] != TOP:
                    z = min(u for (u, x), w in inside.items()
                            if x == v and child[b, u] != TOP
                            and child[b, v] == plus(child[b, u], w))
                    records[v].add((z, v))
    for s in subsets(vertices - {r}):
        for C, x in pieces:
            X = C & s
            check(x in C and r not in C)
            check(cut(cap, C) <= cut(cap, C | s))
            check(cut(cap, X) <= cut(cap, s))
            for v in X:
                t = sum(1 for e in links if v in e and not set(e) <= C)
                check(len(records[v]) + t <= 2 * cut(links, X))
                check(B * cut(links, X) <= 2 * cut(cap, X))
                if fine:
                    check(3 * B * (len(records[v]) + t) <= 8 * cut(cap, s))
                STAT["vertex_cut_checks"] += 1
        check(B * sum(len(records[v]) for v in s) <= 4 * len(s) * cut(cap, s))
    J = {edge: arcs[edge] for row in records.values() for edge in row}
    STAT["pruned_arcs"] += len(arcs) - len(J)
    if fine:
        counts = {v: len(records[v]) for v in vertices}
        counts[r] = -sum(counts[v] for v in vertices if v != r)
        route_test(vertices, root, counts, r, B)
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


def forest_tests():
    """Check forest ownership, terminal accounting and simultaneous tour traffic."""
    for p in (2, 11, 64, 97, 128):
        s = (2 * p - 1).bit_length()
        V = set(range(p))
        for case in ("complete", "bridge", "disconnected", "path"):
            edges = {e for e in combinations(range(p), 2)
                     if case == "complete" or
                     (case in ("bridge", "disconnected") and
                      (e[0] < p // 2) == (e[1] < p // 2)) or
                     (case in ("bridge", "path") and e[1] == e[0] + 1)}
            rest = set(edges)
            forest_edges = set()
            owners, slots, buckets = {}, Counter(), defaultdict(set)
            for i in range(s):
                for j in range(i, s):
                    pending = set(V)
                    adj, children = defaultdict(set), defaultdict(list)
                    for a, b in rest:
                        adj[a].add(b)
                        adj[b].add(a)
                    total = 0
                    while pending:
                        root = min(pending)
                        pending.remove(root)
                        todo = deque([root])
                        while todo:
                            a = todo.popleft()
                            for b in sorted(adj[a] & pending):
                                pending.remove(b)
                                children[a].append(b)
                                todo.append(b)
                                edge = und(a, b)
                                check(edge not in forest_edges and edge in rest)
                                forest_edges.add(edge)
                                rest.remove(edge)

                        tour = []

                        def visit(a):
                            owners[i, j, a] = root
                            tour.append(a)
                            for b in children[a]:
                                visit(b)
                                tour.append(a)

                        def merge(l, r, depth):
                            check(depth <= s)
                            if r - l <= 1:
                                return
                            mid = (l + r) // 2
                            for x in range(l, mid):
                                slots[depth, und(tour[x], tour[x + 1])] += 1
                            merge(l, mid, depth + 1)
                            merge(mid, r, depth + 1)

                        visit(root)
                        check(len(tour) == 2 * len(set(tour)) - 1)
                        merge(0, len(tour), 0)
                        total += sum(a % s in (i, j) for a in set(tour))
                    check(total <= 2 * ((p + s - 1) // s))
            check(max(slots.values(), default=0) <= 2)
            check(edges == rest | forest_edges and not rest & forest_edges)
            for a, b in rest:
                check(all(owners[i, j, a] == owners[i, j, b]
                          for i in range(s) for j in range(i, s)))
                i, j = und(a % s, b % s)
                buckets[i, j, owners[i, j, a]].add((a, b))
            check(sum(map(len, buckets.values())) == len(rest))
            if case == "bridge" and p >= 97:
                check(len({key[2] for key in buckets}) >= 2)
            if case == "complete" and p >= 97:
                check(len(buckets) == s * (s + 1) // 2)
            STAT["residual_edges"] += len(rest)
            STAT["forest_inputs"] += 1
    check(STAT["residual_edges"] > 0)


def small_tree(vertices, links, B):
    """Small integer summaries. Keep a lower factor of 3/4 on every cut."""
    cuts = list(subsets(vertices))

    def build(edges):
        if len(edges) == 1:
            return {edges[0]: B}, None
        k = len(edges) // 2
        left, right = build(edges[:k]), build(edges[k:])
        old = {**left[0], **right[0]}
        floor = {s: 3 * B * cut(dict.fromkeys(edges, 1), s) // 4 for s in cuts}
        light = {e: w - 1 for e, w in old.items()}
        for e in sorted(light):
            w = light.pop(e)
            if any(cut(light, s) < floor[s] for s in cuts):
                light[e] = w
            else:
                STAT["omitted_links"] += 1
        check(all(floor[s] <= cut(light, s) <= cut(old, s) for s in cuts))
        return light, (left, right)

    return build(sorted(links))


def packet_walks(vertices, f, sink):
    """Use a separate named copy for each unit of integral flow."""
    incoming, outgoing = defaultdict(list), defaultdict(list)
    for (u, v), x in sorted(f.items()):
        if x < 0:
            u, v = v, u
        for i in range(abs(x)):
            outgoing[u].append((u, v, i))
            incoming[v].append((u, v, i))
    follow, starts = {}, []
    for v in sorted(vertices):
        follow.update(zip(incoming[v], outgoing[v]))
        starts.extend(outgoing[v][len(incoming[v]):])
    used = set()
    for e in starts:
        walk = [e[0]]
        while e is not None:
            check(e not in used and walk[-1] == e[0])
            used.add(e)
            walk.append(e[1])
            e = follow.get(e)
        check(walk[0] != sink and walk[-1] == sink)
        yield walk


def route_test(vertices, root, counts, r, B):
    """Check every lifting cut, then follow the resulting packet walks."""
    M = (8 * (len(vertices) - 1) + 2) // 3
    cuts = list(subsets(vertices))

    def solve(cap, a, t, extra):
        lifted = {e: (t + extra) * w // B for e, w in cap.items()}
        for side in cuts:
            need = B * abs(sum(a[v] for v in side))
            check(need <= t * cut(cap, side) <= B * cut(lifted, side))
        return integral_flow(vertices, lifted, a)

    def lift(node, f, t, extra):
        cap, children = node
        check(all(B * abs(x) <= t * cap[e] for e, x in f.items()))
        if children is None:
            return f
        left, right = children
        both = {**left[0], **right[0]}
        a = divergence(vertices, f)
        unionflow = solve(both, a, t, extra)
        result = {}
        for child in children:
            sub = {e: unionflow[e] for e in child[0]}
            result.update(lift(child, sub, t + extra, extra))
        check(divergence(vertices, result) == a)
        return result

    # Test the integral-unit construction using the available scale B as
    # the public multiplier. Also test the exact application multiplier M
    # with generic floor rounding on this same, independently chosen tree.
    check(M <= B)
    h = lift(root, solve(root[0], counts, B, 0), B, 0)
    check(divergence(vertices, h) == counts and all(abs(x) <= B for x in h.values()))
    STAT["integral_unit_lifts"] += 1
    g = lift(root, solve(root[0], counts, M, 2), M + 2, 2)
    check(divergence(vertices, g) == counts)
    STAT["multiple_copies"] += sum(abs(x) > 1 for x in g.values())
    sent = Counter()
    for walk in packet_walks(vertices, g, r):
        sent[walk[0]] += 1
        STAT["routed_packets"] += 1
    check(all(sent[x] == counts[x] for x in vertices if x != r))
    STAT["flow_calls"] += 1


def trim(walk):
    """Compare the frontier scan and both marking sweeps with all repeats."""
    L = len(walk) - 1
    last = {v: i for i, v in enumerate(walk)}
    records = []
    totals = [0, 0]
    far = start = frontier = 0
    for i, v in enumerate(walk[:-1]):
        if last[v] > far:
            start, far = i, last[v]
        if i != frontier:
            continue
        if far <= i:
            frontier = i + 1
            continue
        check(start <= i < far and walk[start] == walk[far])
        totals[len(records) % 2] += far - start
        records.append((start, i, far))
        frontier = far
    check(frontier == L)
    covered = {x for i, j in combinations(range(L + 1), 2)
               if walk[i] == walk[j] for x in range(i, j)}
    check(len(covered) >= L - len(last) + 1)
    check(covered == {x for a, _, b in records for x in range(a, b)})
    for parity in range(2):
        part = records[parity::2]
        check(all(b <= c for (_, _, b), (c, _, _) in zip(part, part[1:])))
    parity = int(totals[1] > totals[0])
    winners = {i: (a, b) for a, i, b in records[parity::2]}
    marked = set()
    left = L
    for i in reversed(range(L)):
        if i in winners:
            left = winners[i][0]
        if i > left:
            marked.add(i - 1)
    right = 0
    for i in range(L):
        if i in winners:
            right = winners[i][1]
        if i < right:
            marked.add(i)
    check(marked == {x for a, b in winners.values() for x in range(a, b)})
    check(len(marked) == max(totals) and 2 * len(marked) >= len(covered))
    result = [walk[0]]
    for i, v in enumerate(walk[1:]):
        if i not in marked:
            check(result[-1] == walk[i])
            result.append(v)
    check(result[-1] == walk[-1] and len(result) + len(marked) == len(walk))
    STAT["walks_checked"] += 1
    return result


def reduce_component(walk, n, circuit):
    """Keep blocks across iterations. Substitute a maximal matching on small blocks."""
    check((walk[0] == walk[-1]) == circuit)
    blocks = [list(walk[i:i + 2]) for i in range(len(walk) - 1)]

    def potential():
        return sum(n + len(block) - 1 for block in blocks)

    while len(blocks) > 1:
        before = potential()
        b = len(blocks)
        small = [len(block) - 1 < 4 * n for block in blocks]
        candidates = [i for i in range(b if circuit else b - 1)
                      if small[i] and small[(i + 1) % b]]
        matched, used = set(), set()
        for i in sorted(candidates, key=lambda j: (17 * j + b) % 43):
            j = (i + 1) % b
            if i not in used and j not in used:
                used.update((i, j))
                matched.add(i)
        check(len(candidates) <= 8 * len(matched))
        new = []
        for i, block in enumerate(blocks):
            if i in matched:
                tail = blocks[(i + 1) % b]
                check(block[-1] == tail[0])
                block = block + tail[1:]
            elif i in used:
                continue
            elif not small[i]:
                old = len(block) - 1
                block = trim(block)
                check(8 * (len(block) - 1) <= 5 * old)
            if len(block) > 1:
                new.append(block)
        blocks = new
        check(all(1 <= len(x) - 1 < 8 * n for x in blocks))
        check(all(x[-1] == y[0] for x, y in zip(blocks, blocks[1:])))
        if circuit:
            check(not blocks or blocks[-1][-1] == blocks[0][0])
        else:
            check(blocks[0][0] == walk[0] and blocks[-1][-1] == walk[-1])
        check(16 * (before - potential()) >= n * b)
        check(144 * potential() <= 143 * before)
        STAT["block_matchings"] += 1
    return [] if circuit else blocks[0]


def trail_tests():
    for n in [35, 65, 97]:
        # Test both an Euler tour and the open walk obtained by cutting it.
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
        check(reduce_component(tour, n, True) == [])
        old = tour[:-1]
        edges = set(zip(old, old[1:]))
        check(len(edges) == len(old) - 1)
        new = reduce_component(old, n, False)
        check(len(new) <= 8 * n and set(zip(new, new[1:])) <= edges)
        check(len(set(zip(new, new[1:]))) == len(new) - 1)
        check((new[0], new[-1]) == (tour[0], tour[-2]))
    for n in (3, 7, 16):
        walk = list(range(n)) * (2 * n) + [0]
        reduce_component(walk, n, True)
        reduce_component(walk[:-1], n, False)


def plan_parameters():
    """Check rounding and the factorial tail estimate with integer arithmetic."""
    sizes = set(range(2, 150))
    sizes.update((1 << b) + offset for b in range(8, 42) for offset in (-1, 0, 1))
    for p in sorted(sizes):
        s = (2 * p - 1).bit_length()
        K = 12 * s
        i = 0
        while True:
            h = min(p, K << i)
            count = p if i == 0 else (p + (1 << (i - 1)) - 1) >> (i - 1)
            check(count * (1 << i) <= 4 * p and count * h <= 4 * K * p)
            r, q = 2 << (i // 2), (128 * K + i) // (i + 1)
            k = r * K
            check((3 * count * k)**4 * (1 << (i + 1)) <= (p * q)**4)
            # Count all phases, levels and both directions for one delay vector.
            check(2 * s * (3 * s) * p * (2 * p + 1) < 1 << (32 * K))
            m, depth = p, 0
            while m:
                depth += 1
                if m < k:
                    break
                check(2 * r * (m // r) >= m)
                m //= r
            check((i + 1) * depth <= 3 * s)
            STAT["plan_parameters"] += 1
            if h == p:
                break
            i += 1


def delay_test():
    """Compare capped distributions to exhaustive enumeration in F_8."""
    Q, k = 8, 3

    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & Q:
                x ^= 0b1011
        return z

    # Each job visits both links twice. The load of either link is eight.
    rows = [[(0, 2), (0, 2), (1, 3), (1, 3)],
            [(0, 3), (1, 2), (0, 1), (2, 3)]]
    bins = [(row, t) for row in rows for t in range(Q + 3)]

    def value(start, delays, row, t):
        return min(k, sum(t - d in row[start + i] for i, d in enumerate(delays)))

    def hist(start, entries):
        return [Counter(value(start, v, row, t) for v in entries)
                for row, t in bins]

    def error(a, b, na, nb):
        return max(sum(abs(Fraction(x[j], na) - Fraction(y[j], nb))
                       for j in range(k + 1)) for x, y in zip(a, b))

    levels = [(i, [(z,) for z in range(Q)], Fraction(0)) for i in range(4)]
    while len(levels) > 1:
        pairs = list(zip(levels[::2], levels[1::2]))
        products = [hist(a[0], [x + y for x in a[1] for y in b[1]])
                    for a, b in pairs]
        samples = []
        for slope, shift in product(range(Q), repeat=2):
            cur = []
            for a, b in pairs:
                entries = [x + b[1][mul(slope, z) ^ shift]
                           for z, x in enumerate(a[1])]
                cur.append((entries, hist(a[0], entries)))
            samples.append(cur)
        for i, target in enumerate(products):
            for u, counts in enumerate(target):
                for j in range(k + 1):
                    vals = [x[i][1][u][j] for x in samples]
                    check(sum(vals) == Q * counts[j])
                    check(sum((Q * v - counts[j])**2 for v in vals) <= Q**5)
                    STAT["moment_checks"] += 1

        # Use the least achievable maximum error for these toy lists.
        def penalty(cur):
            return max(error(sample[1], target, Q, Q**2)
                       for sample, target in zip(cur, products))

        best = min(samples, key=penalty)
        nxt = []
        for (a, b), target, (entries, observed) in zip(pairs, products, best):
            local = error(observed, target, Q, Q**2)
            size = len(entries[0])
            exact = hist(a[0], list(product(range(Q), repeat=size)))
            actual = error(observed, exact, Q, Q**size)
            check(actual <= local + a[2] + b[2])
            nxt.append((a[0], entries, actual))
        levels = nxt
    loads = [max(value(0, v, row, t) for row, t in bins) for v in levels[0][1]]
    check(min(loads) < k)
    check(max(value(0, (0, 0, 1, 1), row, t) for row, t in bins) == k)


def repeated_walks():
    for n in range(2, 10):
        for v in product(range(3), repeat=n):
            if all(x != y for x, y in zip(v, v[1:])):
                trim(v)
    shortened = trim([0, 1, 2] * 11 + [0, 1])
    check(shortened[0] == 0 and shortened[-1] == 1 and len(shortened) < 35)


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
                ans = recurse(vertices, links, labels(w), bits + mode,
                              fine=(mode == 1 and (bits % 43 == 0 or n < 4)))
                enc = {e: (n + 1) * weight + 1 for e, weight in w.items()}
                ref = floyd(vertices, enc, scalar=True)
                check(all(ans[e] == (TOP if d == INF else divmod(d, n + 1))
                          for e, d in ref.items()))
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
            arcs = labels(arcs)
            recurse(vertices, links, arcs, mode, True)
            planned_apsp(vertices, arcs, True)
            STAT["weighted_inputs"] += 1


def filter_stress():
    vertices = set(range(14))
    arcs = {(i, i + 1): 1 for i in range(13)}
    arcs.update({(i, i - 1): 2 for i in range(1, 14)})
    arcs = labels(arcs)
    ref = floyd(vertices, arcs)
    planned_apsp(vertices, arcs, True)
    for k in range(6):
        M = {a: {b: ((b * 19 + k * b * a + 3 * a) % 31, 1) for b in vertices}
             for a in range(5)}
        for ratio in (2, 4, 8):
            filter_jobs(vertices, arcs, set(M), vertices, M, ref, ratio)


def check_signed(V, links, raw, salt, known=None):
    """Compare pair-valued recursion to scalar reweighting and decoding."""
    n = len(V)
    expected = floyd(V, raw, scalar=True)
    rows = {(s, v): w for s in V for v, w in bf(V, raw, s, n - 1, scalar=True).items()}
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
    encoded = floyd(V, ell, scalar=True)
    result = recurse(V, links, labels(raw), salt, True)
    for (u, v), x in encoded.items():
        if x == INF:
            check(result[u, v] == TOP and expected[u, v] == INF)
        else:
            weight, hops = divmod(x, n + 1)
            check(result[u, v] == (weight - p[u] + p[v], hops))
            check(result[u, v][0] == expected[u, v])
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


def signed_triangles():
    """Use simple paths and cycles as a direct oracle, without Floyd or merging."""
    V = range(3)
    edges = [(u, v) for u in V for v in V if u != v]
    cycles = [(0, 1, 0), (0, 2, 0), (1, 2, 1), (0, 1, 2, 0), (0, 2, 1, 0)]
    for assignment in product((INF, -1, 0, 1), repeat=6):
        w = dict(zip(edges, assignment))
        if len({und(*e) for e in edges if w[e] != INF}) < 2:
            continue
        negative = any(sum(w[e] for e in zip(c, c[1:])) < 0 for c in cycles)
        pi = dict.fromkeys(V, 0)
        for _ in V:
            prev = pi
            pi = {v: min([prev[v]] + [prev[u] + w[u, v] for u in V if u != v])
                  for v in V}
        check((pi != prev) == negative)
        if negative:
            STAT["triangles_negative"] += 1
            continue
        STAT["triangles_feasible"] += 1
        enc = {(u, v): 4 * (w[u, v] + pi[u] - pi[v]) + 1
               for u, v in edges if w[u, v] < INF}
        check(min(enc.values()) > 0)
        D = {(u, v): x for u in V for v, x in bf(V, enc, u, 2, scalar=True).items()}
        arcs = labels({e: w[e] for e in enc})
        pairs = {(u, v): x for u in V for v, x in bf(V, arcs, u, 2).items()}
        for u, v in edges:
            z = 3 - u - v
            d, hops = min((w[u, v], 1), (w[u, z] + w[z, v], 2))
            if d == INF:
                check(D[u, v] == INF and pairs[u, v] == TOP)
                continue
            check(divmod(D[u, v], 4) == (d + pi[u] - pi[v], hops))
            check(pairs[u, v] == (d, hops))
            for backward in (False, True):
                a, b, weight = u, v, 0
                for _ in range(hops):
                    check(a != b)
                    if backward:
                        x = min(i for i in V if (i, b) in enc
                                and plus(pairs[a, i], arcs[i, b]) == pairs[a, b])
                        weight += w[x, b]
                        b = x
                    else:
                        x = min(i for i in V if (a, i) in enc
                                and plus(arcs[a, i], pairs[i, b]) == pairs[a, b])
                        weight += w[a, x]
                        a = x
                check(a == b and weight == d)
    check(STAT["triangles_negative"] + STAT["triangles_feasible"] == 4050)


def barrier_triangle(B):
    """One final compression for z = 4, via exact 2-by-2 Laplacian pencils."""
    # Ground vertex 2. An edge vector d is represented by a weight times dd^T.
    r, m = 96, 3
    edges = [(1, -1), (1, 0), (0, 1)]

    def quadratic(M, v):
        x, y = v
        a, b, c = M
        return a * x * x + 2 * b * x * y + c * y * y

    def pencil(weights):
        x, y, z = weights
        return x + y, -x, x + z

    D = pencil([B] * 3)
    coeff = [Fraction(0)] * 3
    upper, lower = Fraction(2 * r), Fraction(-2 * r)
    delta = 1 + Fraction(4, r)

    def inverse(barrier, sign):
        a, b, c = pencil([sign * B * (barrier - w) for w in coeff])
        det = a * c - b * b
        check(a > 0 and det > 0)
        return c / det, -b / det, a / det

    def potential(P):
        return B * sum(quadratic(P, e) for e in edges)

    def score(P, drop, sign, e):
        a, b, c = P
        x, y = e
        v = (a * x + b * y, b * x + c * y)
        return B * (quadratic(D, v) / drop + sign * quadratic(P, e))

    high = low = Fraction(1, r)
    for _ in range(2 * r * r):
        upper += delta
        lower += 1
        X = inverse(upper, 1)
        Y = inverse(lower, -1)
        du, dl = high - potential(X), potential(Y) - low
        check(du > 0 and dl > 0)
        U = [score(X, du, 1, e) for e in edges]
        L = [score(Y, dl, -1, e) for e in edges]
        check(sum(L) - sum(U) >= Fraction(1, r))
        i = next(j for j in range(m) if L[j] - U[j] >= Fraction(1, m * r))
        j = -((-U[i] * (m * r)) // 1)
        check(1 <= j <= 2 * m * r and U[i] <= Fraction(j, m * r) <= L[i])
        coeff[i] += Fraction(m * r, j)
        high = potential(inverse(upper, 1))
        low = potential(inverse(lower, -1))
        check(max(high, low) <= Fraction(1, r))
        STAT["barrier_steps"] += 1
    final = pencil([B * w / upper for w in coeff])
    weights = [(B * w) // upper for w in coeff]
    rounded = pencil(weights)
    for v in ((1, 0), (0, 1), (1, 1)):
        original = quadratic(D, v)
        check(15 * original <= 16 * quadratic(final, v) <= 16 * original)
        check(7 * original <= 8 * quadratic(rounded, v) <= 8 * original)
    return weights


def forest_lift():
    """Exercise a public summary and its integer lift with tight sink demand."""
    p = 128
    V = set(range(p))
    s = (2 * p - 1).bit_length()
    k = s * (s + 1) // 2
    x, y, z = 40, 48, 56
    check(k < x and x % s == y % s == z % s)
    B = (8 * (p - 1) + 2) // 3
    check(B >= 24 * (s + 1))
    # Every remaining hub is adjacent to all higher IDs. Minimum-ID BFS
    # removes the corresponding star, leaving isolated older hubs.
    triangle = [(x, y), (x, z), (y, z)]
    rest = {(i, j) for i in range(k) for j in range(i + 1, p)} | set(triangle)
    fixed = {}
    for i in range(k):
        star = {(i, j) for j in range(i + 1, p)}
        check(star <= rest and all(a >= i for a, _ in rest))
        rest -= star
        fixed.update(dict.fromkeys(star, B))
    check(rest == set(triangle))
    # Keep the three edges exactly in the binary merges. At the tree
    # root perform the extra compression. Use common units B = M.
    final = dict(zip(triangle, barrier_triangle(B)))
    root = {**fixed, **final}
    # Up to permutations of the hubs and of the ordinary leaves, a cut
    # is specified by two counts and a subset of the three special leaves.
    # Test the cut inequality underlying the small-cut refinement at z = 4.
    leaves = p - k
    for side in subsets({x, y, z}):
        residual = len(side) * (3 - len(side))
        units = cut(final, side)
        for hubs in range(k + 1):
            for ordinary in range(leaves - 3 + 1):
                inside = ordinary + len(side)
                f = (hubs * (k - hubs) + hubs * (leaves - inside)
                     + (k - hubs) * inside)
                actual = f + residual
                approx = B * f + units
                check(not residual or f >= k)
                check(0 <= 3 * (B * actual - approx) <= max(0, approx - B * k))
                if actual <= k:
                    check(approx == B * actual)
                STAT["forest_cut_classes"] += 1
    retained = final[x, y] + min(final[x, z], final[y, z])
    check(0 < retained <= 2 * B)
    demand = dict.fromkeys(V, 0)
    demand[x] = k * B + retained
    demand[y] = -demand[x]
    flow = integral_flow(V, root, demand)
    on_data = {e: flow[e] for e in final}
    div = divergence(V, on_data)
    check(div[x] == retained and div[y] == -retained)
    # Lift the restricted divergence to the three original edges.
    restored = integral_flow(V, dict.fromkeys(triangle, B), div)
    physical = {**{e: flow[e] for e in fixed}, **restored}
    check(divergence(V, physical) == demand)
    check(all(abs(v) <= B for v in physical.values()))
    check(all(flow[i, x] == -B and flow[i, y] == B for i in range(k)))
    STAT["lifted_triangle_units"] += retained


def main():
    forest_tests()
    graph_tests()
    signed_test()
    signed_triangles()
    forest_lift()
    trail_tests()
    repeated_walks()
    delay_test()
    plan_parameters()
    filter_stress()
    for name in ("lifted_triangle_units", "multiple_copies", "pruned_arcs", "omitted_links", "moment_checks",
                 "routed_packets", "walks_checked", "filter_states", "integral_unit_lifts"):
        check(STAT[name] > 0, "missing coverage " + name)
    check(STAT["max_sends"] >= 2)
    print("PASS  deterministic finite checks")
    for name in sorted(STAT):
        print("  %-24s %d" % (name, STAT[name]))


if __name__ == "__main__":
    main()
