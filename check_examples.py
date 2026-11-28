"""Check the partition characterization on the connected bipartite graphs through order eight.

Pass the path to nauty's geng as the sole command-line argument.
Copyright 2026 Ronak Patel (Avon Labs). SPDX-License-Identifier: Apache-2.0
"""
from itertools import combinations
from pathlib import Path
import subprocess
import sys


def decode_graph6(code):
    order = ord(code[0]) - 63
    bits = ''.join(f'{ord(c) - 63:06b}' for c in code[1:])
    pairs = ((i, j) for i in range(order) for j in range(i))
    return set(range(order)), [pair for pair, bit in zip(pairs, bits) if bit == '1']


def neighbors(vertices, edges):
    result = {v: set() for v in vertices}
    for x, y in edges:
        result[x].add(y)
        result[y].add(x)
    return result


def distances(graph, vertices):
    root = min(vertices)
    distance = {root: 0}
    queue = [root]
    for x in queue:
        for y in graph[x] & vertices:
            if y not in distance:
                distance[y] = distance[x] + 1
                queue.append(y)
    return distance


def check(code):
    vertices, edges = decode_graph6(code)
    order = len(vertices)
    graph = neighbors(vertices, edges)
    dist = distances(graph, vertices)
    assert len(dist) == order and all(dist[x] % 2 != dist[y] % 2 for x, y in edges)
    independent = max(size for size in range(order + 1)
                      if any(all(x not in subset or y not in subset for x, y in edges)
                             for subset in combinations(vertices, size)))
    leaves = 0
    for tree_edges in combinations(edges, order - 1):
        tree = neighbors(vertices, tree_edges)
        if len(distances(tree, vertices)) == order:
            leaves = max(leaves, sum(len(adjacent) == 1 for adjacent in tree.values()))
    equality = leaves + order == 2 * independent + 1
    cuts = {v for v in vertices if len(distances(graph, vertices - {v})) < order - 1}
    partition_exists = False
    for parity in range(2):
        side = {v for v in vertices if dist[v] % 2 == parity}
        if all(len(graph[v]) <= 2 for v in side) and vertices - side <= cuts:
            partition_exists = True
    assert equality == partition_exists, code
    return equality


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python3 check_examples.py /path/to/geng')
    generator = Path(sys.argv[1]).resolve(strict=True)
    checked = equal = 0
    for n in range(3, 9):
        graphs = subprocess.check_output([generator, '-cbq', str(n)], text=True).splitlines()
        found = sum(check(code) for code in graphs)
        print(n, len(graphs), found)
        checked += len(graphs)
        equal += found
    assert (checked, equal) == (252, 23)
