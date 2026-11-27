import Std

/-!
# An exact certificate for the cube-corner split

All endpoint coordinates are scaled by thirteen. Each of the thirteen
segments is used with probability one thirteenth. The projected intervals
are counted with multiplicity; their interiors have constant total density.
-/

namespace FractionalPlanks.Certificate

abbrev Point := Nat × Nat × Nat
abbrev Segment := Point × Point

def center : Point := (5, 5, 5)

def cost (p : Point) : Nat :=
  let d := fun x : Nat => (x - 5) + (5 - x)
  d p.1 + d p.2.1 + d p.2.2

def inCube (p : Point) : Bool :=
  decide (p.1 ≤ 13 ∧ p.2.1 ≤ 13 ∧ p.2.2 ≤ 13)

def rotate (p : Point) : Point := (p.2.1, p.2.2, p.1)

def rotateSegment (s : Segment) : Segment := (rotate s.1, rotate s.2)

def upper : List Segment :=
  (List.range 4).flatMap fun b =>
    let s := ((1, 5 + 2*b, 11 - 2*b), (5, 7 + 2*b, 13 - 2*b))
    [s, rotateSegment s, rotateSegment (rotateSegment s)]

def diagonal : Segment := ((0, 0, 0), (1, 1, 1))

def segments : List Segment := diagonal :: upper

def splinters : List Point := [(5,0,0), (0,5,0), (0,0,5)]

def coord (i : Fin 3) (p : Point) : Nat :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

def projection (i : Fin 3) (s : Segment) : Nat × Nat :=
  let a := coord i s.1
  let b := coord i s.2
  (min a b, max a b)

def bins : List (Nat × Nat) := [(0,1), (1,5), (5,7), (7,9), (9,11), (11,13)]

def intervalCount (i : Fin 3) (b : Nat × Nat) : Nat :=
  (segments.filter fun s => decide (projection i s = b)).length

theorem segment_count : segments.length = 13 := by decide

theorem endpoints_in_cube :
    segments.all (fun s => inCube s.1 && inCube s.2) = true := by decide

theorem upper_cost_endpoints :
    upper.all (fun s => decide (cost s.1 = 10 ∧ cost s.2 = 10)) = true := by decide

theorem center_in_cube_and_ball : inCube center = true ∧ cost center = 0 := by decide

theorem short_diagonal_in_convex_hull_certificate :
    diagonal.1 = (0,0,0) ∧ (5*diagonal.2.1, 5*diagonal.2.2.1, 5*diagonal.2.2.2) = center := by
  decide

theorem split_points_in_cube_and_ball :
    splinters.all (fun p => inCube p && decide (cost p = 10)) = true := by decide

theorem coordinate_marginal_certificate :
    ([0, 1, 2] : List (Fin 3)).all (fun i =>
      (segments.all (fun s => bins.contains (projection i s))) &&
      (bins.all (fun b => decide (intervalCount i b = b.2 - b.1)))) = true := by
  decide

/- `plankNumerator` is the integral of `8 - |t - 5|` over `[0,13]`,
   multiplied by two to avoid fractions. Its exact value is obtained by
   subtracting the areas of the two triangles from the rectangle. -/
def plankNumerator : Nat := 2*13*8 - (5^2 + 8^2)

theorem separating_plank_integral :
    plankNumerator = 119 ∧
    3*plankNumerator = 357 ∧
    2*13*(3*8 - 10) = 364 ∧
    357*52 = 364*51 ∧ 51 < 52 := by decide

#print axioms segment_count
#print axioms endpoints_in_cube
#print axioms upper_cost_endpoints
#print axioms center_in_cube_and_ball
#print axioms short_diagonal_in_convex_hull_certificate
#print axioms split_points_in_cube_and_ball
#print axioms coordinate_marginal_certificate
#print axioms separating_plank_integral

end FractionalPlanks.Certificate
