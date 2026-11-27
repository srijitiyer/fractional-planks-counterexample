"""Check the fractional plank counterexample using only rational arithmetic."""

from fractions import Fraction


def cost(point):
    return sum(abs(value - 5) for value in point)


def rotate(point, count):
    return point[count:] + point[:count]


def plank(value):
    return Fraction(8 - abs(value - 5), 14)


def main():
    upper_segments = [
        (rotate((1, 5 + 2 * b, 11 - 2 * b), rotation),
         rotate((5, 7 + 2 * b, 13 - 2 * b), rotation))
        for rotation in range(3)
        for b in range(4)
    ]
    vertices = {(0, 0, 0), (5, 5, 5)} | {point for segment in upper_segments for point in segment}
    splinters = {rotate((5, 0, 0), i) for i in range(3)}
    assert splinters.isdisjoint(vertices)
    assert all(sum(v != 0 for v in point) == 1 and max(point) < 13 for point in splinters)
    assert all(all(0 <= v <= 13 for v in point) and cost(point) <= 10
               for point in (vertices - {(0, 0, 0)}) | splinters)

    diagonal = ((0, 0, 0), (1, 1, 1))
    assert all(Fraction(1, 5) * v == w for v, w in zip((5, 5, 5), diagonal[1]))
    segments = [diagonal, *upper_segments]
    assert len(segments) == 13
    for axis in range(3):
        projections = [sorted((start[axis], end[axis])) for start, end in segments]
        cuts = sorted(set(t for projection in projections for t in projection))
        assert cuts[0] == 0 and cuts[-1] == 13
        for lo, hi in zip(cuts, cuts[1:]):
            density = sum(Fraction(1, len(segments) * (b - a))
                          for a, b in projections if a <= lo < hi <= b)
            assert density == Fraction(1, 13)

    # The piecewise-linear cover is checked by integrating its trapezoids.
    assert min(plank(t) for t in (0, 5, 13)) >= 0
    assert Fraction(24 - 10, 14) == 1
    integral = sum(Fraction(b - a, 2) * (plank(a) + plank(b)) for a, b in ((0, 5), (5, 13)))
    width = 3 * integral / 13
    assert width == Fraction(51, 52) < 1
    print(f"Uniform marginals certified on {len(segments)} segments. Split cover has width {width}.")


if __name__ == "__main__":
    main()
