"""Exact check of the original consecutive permutations and their inverses."""
from collections import deque

def graph(n, k):
    adjacency = [set() for _ in range(n)]
    for start in range(n - k + 1):
        block = list(range(start, start + k))
        for left, right in zip(block, block[1:] + block[:1]):
            adjacency[left].add(right)
            adjacency[right].add(left)
    return adjacency

def distances(adjacency, start):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for j in adjacency[i]:
            if j not in dist:
                dist[j] = dist[i] + 1
                queue.append(j)
    return dist

def printed(n, k):
    q = k - 1
    return (2*n + k*(k-4)) // (2*q) + 1 - int(k%2 and 2 <= n%q <= q//2)

def run():
    cases = pairs = 0
    for n in range(3, 49):
        for k in range(2, n):
            adjacency = graph(n, k)
            q = k - 1
            bound = printed(n, k)
            central = distances(adjacency, 0)
            assert len(central) == n and max(central.values()) == bound
            for j, length in central.items():
                blocks, rest = divmod(j, q)
                assert length == blocks + min(rest, q + 1 - rest)
            for i in range(n):
                dist = distances(adjacency, i)
                assert len(dist) == n and max(dist.values()) <= bound
                pairs += n
            cases += 1
    print(f"Exact consecutive-cycle BFS for {cases} graphs through n=48, "
          f"including {pairs} ordered pairs and every endpoint distance.")
if __name__ == "__main__":
    run()
