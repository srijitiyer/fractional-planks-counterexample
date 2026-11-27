import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic

/-!
# A cube-corner split that destroys heftiness

We work in `[0,13]^3`. Summed unnormalised integrals must be at least 13
for every nonnegative fractional plank cover of a hefty set.
-/

open Set MeasureTheory intervalIntegral
open scoped Interval ENNReal

namespace FractionalPlanks

abbrev Point := ℝ × ℝ × ℝ

def cube : Set Point := {p | p.1 ∈ Icc 0 13 ∧ p.2.1 ∈ Icc 0 13 ∧ p.2.2 ∈ Icc 0 13}

def cost (p : Point) : ℝ := |p.1 - 5| + |p.2.1 - 5| + |p.2.2 - 5|

def ballInCube : Set Point := {p ∈ cube | cost p ≤ 10}

private noncomputable def band (b r : ℝ) : Point :=
  (1 + 2 * r, 5 + 2 * b + r, 11 - 2 * b + r)

private def rotate (i : Fin 3) (p : Point) : Point :=
  if i = 0 then p else if i = 1 then (p.2.2, p.1, p.2.1) else (p.2.1, p.2.2, p.1)

private noncomputable def endpoint (i : Fin 4 × Bool × Fin 3) : Point :=
  rotate i.2.2 (band (i.1.val : ℝ) (if i.2.1 then 2 else 0))

noncomputable def initial : Set Point := insert 0 (insert (5, 5, 5) (range endpoint))

theorem initial_finite : initial.Finite := (finite_range endpoint).insert _ |>.insert _

def splinters : Set Point := {p | p = (5,0,0) ∨ p = (0,5,0) ∨ p = (0,0,5)}

noncomputable def split : Set Point := (initial \ {0}) ∪ splinters

def intervalHefty (upper : ℝ) (S : Set Point) : Prop :=
  ∀ (f g h : ℝ → ℝ),
    IntervalIntegrable f volume 0 upper → IntervalIntegrable g volume 0 upper →
    IntervalIntegrable h volume 0 upper →
    (∀ x ∈ Icc (0 : ℝ) upper, 0 ≤ f x ∧ 0 ≤ g x ∧ 0 ≤ h x) →
    (∀ p ∈ S, 1 ≤ f p.1 + g p.2.1 + h p.2.2) →
    upper ≤ (∫ x in (0 : ℝ)..upper, f x) + (∫ x in (0 : ℝ)..upper, g x) +
      ∫ x in (0 : ℝ)..upper, h x

abbrev hefty (S : Set Point) : Prop := intervalHefty 13 S

/-- Width as a nonnegative Lebesgue integral, allowing infinite width. -/
noncomputable def width (upper : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc (0 : ℝ) upper, ENNReal.ofReal (f x)

/-- Heftiness for Lebesgue-measurable fractional covers. Endpoints have zero
measure, while the covering and nonnegativity conditions remain pointwise. -/
def measurableHefty (upper : ℝ) (S : Set Point) : Prop :=
  ∀ (f g h : ℝ → ℝ),
    AEMeasurable f (volume.restrict (Ioc (0 : ℝ) upper)) →
    AEMeasurable g (volume.restrict (Ioc (0 : ℝ) upper)) →
    AEMeasurable h (volume.restrict (Ioc (0 : ℝ) upper)) →
    (∀ x ∈ Icc (0 : ℝ) upper, 0 ≤ f x ∧ 0 ≤ g x ∧ 0 ≤ h x) →
    (∀ p ∈ S, 1 ≤ f p.1 + g p.2.1 + h p.2.2) →
    ENNReal.ofReal upper ≤ width upper f + width upper g + width upper h

private lemma nonnegative_ae {upper : ℝ} {f : ℝ → ℝ}
    (hn : ∀ x ∈ Icc (0 : ℝ) upper, 0 ≤ f x) :
    ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) upper)), 0 ≤ f x :=
  (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hn x (Ioc_subset_Icc_self hx)

theorem ofReal_integral_eq_width {upper : ℝ} {f : ℝ → ℝ} (hu : 0 ≤ upper)
    (hf : IntervalIntegrable f volume 0 upper) (hn : ∀ x ∈ Icc (0 : ℝ) upper, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in (0 : ℝ)..upper, f x) = width upper f := by
  rw [intervalIntegral.integral_of_le hu]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hf) (nonnegative_ae hn)

theorem intervalHefty_iff_measurable {upper : ℝ} {S : Set Point} (hu : 0 ≤ upper) :
    intervalHefty upper S ↔ measurableHefty upper S := by
  have convertWidths (f g h : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 upper)
      (hg : IntervalIntegrable g volume 0 upper) (hh : IntervalIntegrable h volume 0 upper)
      (hn : ∀ x ∈ Icc (0 : ℝ) upper, 0 ≤ f x ∧ 0 ≤ g x ∧ 0 ≤ h x) :
      ENNReal.ofReal ((∫ x in (0 : ℝ)..upper, f x) + (∫ x in (0 : ℝ)..upper, g x) +
        ∫ x in (0 : ℝ)..upper, h x) = width upper f + width upper g + width upper h := by
    have hnF := intervalIntegral.integral_nonneg (μ := volume) hu fun x hx => (hn x hx).1
    have hnG := intervalIntegral.integral_nonneg (μ := volume) hu fun x hx => (hn x hx).2.1
    have hnH := intervalIntegral.integral_nonneg (μ := volume) hu fun x hx => (hn x hx).2.2
    rw [ENNReal.ofReal_add (add_nonneg hnF hnG) hnH, ENNReal.ofReal_add hnF hnG,
      ofReal_integral_eq_width hu hf (fun x hx => (hn x hx).1),
      ofReal_integral_eq_width hu hg (fun x hx => (hn x hx).2.1),
      ofReal_integral_eq_width hu hh (fun x hx => (hn x hx).2.2)]
  constructor
  · intro original f g h hf hg hh hn cover
    rcases eq_or_lt_of_le (le_top (a := width upper f + width upper g + width upper h)) with
      infinite | finite
    · exact le_top.trans_eq infinite.symm
    have isIntegrable (u : ℝ → ℝ) (hm : AEMeasurable u (volume.restrict (Ioc (0 : ℝ) upper)))
        (hnn : ∀ x ∈ Icc (0 : ℝ) upper, 0 ≤ u x) (hw : width upper u < ⊤) :
        IntervalIntegrable u volume 0 upper :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
        ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (nonnegative_ae hnn)).mpr hw⟩
    rcases ENNReal.add_lt_top.mp finite with ⟨fgFinite, hFinite⟩
    rcases ENNReal.add_lt_top.mp fgFinite with ⟨fFinite, gFinite⟩
    have hiF := isIntegrable f hf (fun x hx => (hn x hx).1) fFinite
    have hiG := isIntegrable g hg (fun x hx => (hn x hx).2.1) gFinite
    have hiH := isIntegrable h hh (fun x hx => (hn x hx).2.2) hFinite
    rw [← convertWidths f g h hiF hiG hiH hn]
    exact ENNReal.ofReal_le_ofReal (original f g h hiF hiG hiH hn cover)
  · intro original f g h hf hg hh hn cover
    have measurable (u : ℝ → ℝ) (hi : IntervalIntegrable u volume 0 upper) :
        AEMeasurable u (volume.restrict (Ioc (0 : ℝ) upper)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hi).aemeasurable
    have lower := original f g h (measurable f hf) (measurable g hg) (measurable h hh) hn cover
    rw [← convertWidths f g h hf hg hh hn] at lower
    have nn (u : ℝ → ℝ) (hi : ∀ x ∈ Icc (0 : ℝ) upper, 0 ≤ u x) :
        0 ≤ ∫ x in (0 : ℝ)..upper, u x := intervalIntegral.integral_nonneg (μ := volume) hu hi
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (add_nonneg (nn f (fun x hx => (hn x hx).1)) (nn g (fun x hx => (hn x hx).2.1)))
      (nn h (fun x hx => (hn x hx).2.2)))).mp lower

private lemma cube_convex : Convex ℝ cube := by
  intro p hp q hq a b ha hb hab
  change p.1 ∈ Icc (0 : ℝ) 13 ∧ p.2.1 ∈ Icc (0 : ℝ) 13 ∧ p.2.2 ∈ Icc (0 : ℝ) 13 at hp
  change q.1 ∈ Icc (0 : ℝ) 13 ∧ q.2.1 ∈ Icc (0 : ℝ) 13 ∧ q.2.2 ∈ Icc (0 : ℝ) 13 at hq
  have bounds (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 13) (hy : y ∈ Icc (0 : ℝ) 13) :
      a*x+b*y ∈ Icc (0 : ℝ) 13 := by
    constructor <;> nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1,
      mul_nonneg ha (show 0 ≤ 13 - x by linarith [hx.2]),
      mul_nonneg hb (show 0 ≤ 13 - y by linarith [hy.2])]
  exact ⟨bounds p.1 q.1 hp.1 hq.1, bounds p.2.1 q.2.1 hp.2.1 hq.2.1,
    bounds p.2.2 q.2.2 hp.2.2 hq.2.2⟩

private lemma convex_body : Convex ℝ ballInCube := by
  intro p hp q hq a b ha hb hab
  have abs_le (x y : ℝ) : |a*x + b*y - 5| ≤ a * |x-5| + b * |y-5| := by
    have hd : a*x + b*y - 5 = a*(x-5) + b*(y-5) := by nlinarith
    rw [hd]
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a*(x-5)) (b*(y-5))
  refine ⟨cube_convex hp.1 hq.1 ha hb hab, ?_⟩
  change |a*p.1+b*q.1-5| + |a*p.2.1+b*q.2.1-5| + |a*p.2.2+b*q.2.2-5| ≤ 10
  have hp0 := hp.2
  have hq0 := hq.2
  unfold cost at hp0 hq0
  nlinarith [abs_le p.1 q.1, abs_le p.2.1 q.2.1, abs_le p.2.2 q.2.2,
    mul_nonneg ha (show 0 ≤ 10 - (|p.1-5| + |p.2.1-5| + |p.2.2-5|) by linarith),
    mul_nonneg hb (show 0 ≤ 10 - (|q.1-5| + |q.2.1-5| + |q.2.2-5|) by linarith)]

private lemma splinters_mem : splinters ⊆ ballInCube := by
  intro p hp
  change p = (5,0,0) ∨ p = (0,5,0) ∨ p = (0,0,5) at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [ballInCube, cube, cost]

private lemma smallDiagonal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (x,x,x) ∈ convexHull ℝ initial := by
  have hx' : x / 5 ≤ 1 := by linarith [hx.2]
  have h0 : (0 : Point) ∈ convexHull ℝ initial :=
    subset_convexHull ℝ initial (mem_insert _ _)
  have hc : (5,5,5) ∈ convexHull ℝ initial := by
    apply subset_convexHull ℝ initial
    exact mem_insert_of_mem 0 (mem_insert _ _)
  have h := convex_convexHull ℝ initial h0 hc (sub_nonneg.mpr hx')
    (div_nonneg hx.1 (by norm_num)) (show 1-x/5+x/5=1 by ring)
  convert h using 1
  simp

private lemma stripIntegrable {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 13)
    {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h13 : b ≤ 13) : IntervalIntegrable f volume a b := by
  apply h.mono_set
  rw [uIcc_of_le hab, uIcc_of_le (show (0 : ℝ) ≤ 13 by norm_num)]
  exact Icc_subset_Icc h0 h13

private lemma adjacent {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 13)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 13) :
    (∫ x in a..b, F x) + (∫ x in b..c, F x) = ∫ x in a..c, F x :=
  integral_add_adjacent_intervals (stripIntegrable hF ha hab (hbc.trans hc))
    (stripIntegrable hF (ha.trans hab) hbc hc)

private lemma upper_membership (b r : ℝ) (hb : b ∈ Icc (0 : ℝ) 3) (hr : r ∈ Icc (0 : ℝ) 2) :
    let x := 1+2*r
    let y := 5+2*b+r
    let z := 11-2*b+r
    (x,y,z) ∈ ballInCube ∧ (z,x,y) ∈ ballInCube ∧ (y,z,x) ∈ ballInCube := by
  have h1 := hb.1
  have h2 := hb.2
  have h3 := hr.1
  have h4 := hr.2
  have hx : 1+2*r-5 ≤ 0 := by linarith
  have hy : 0 ≤ 5+2*b+r-5 := by linarith
  have hz : 0 ≤ 11-2*b+r-5 := by linarith
  simp only [ballInCube, cube, cost, Set.mem_setOf_eq, Set.mem_Icc,
    abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hz]
  repeat' (first | constructor | linarith)

private lemma endpoint_mem_body (i : Fin 4 × Bool × Fin 3) : endpoint i ∈ ballInCube := by
  rcases i with ⟨b, side, rot⟩
  let r : ℝ := if side then 2 else 0
  have hb : (b.val : ℝ) ∈ Icc 0 3 := by
    constructor
    · positivity
    · exact_mod_cast Nat.le_of_lt_succ b.isLt
  have hr : r ∈ Icc 0 2 := by cases side <;> norm_num [r]
  have ⟨h0, h1, h2⟩ := upper_membership b.val r hb hr
  fin_cases rot
  · simpa [endpoint, rotate, band, r] using h0
  · simpa [endpoint, rotate, band, r] using h1
  · simpa [endpoint, rotate, band, r] using h2

private lemma original_nonzero_mem_body : initial \ {0} ⊆ ballInCube := by
  rintro p ⟨hp, hn⟩
  rcases mem_insert_iff.mp hp with rfl | hp
  · exact False.elim (hn (mem_singleton _))
  rcases mem_insert_iff.mp hp with rfl | ⟨i, rfl⟩
  · norm_num [ballInCube, cube, cost]
  · exact endpoint_mem_body i

private lemma band_membership (k : Fin 4) (i : Fin 3) (r : ℝ) (hr : r ∈ Icc 0 2) :
    rotate i (band k.val r) ∈ convexHull ℝ initial := by
  have at_left : endpoint (k, false, i) ∈ convexHull ℝ initial :=
    subset_convexHull ℝ initial (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self _)))
  have at_right : endpoint (k, true, i) ∈ convexHull ℝ initial :=
    subset_convexHull ℝ initial (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self _)))
  have interpolated := convex_convexHull ℝ initial at_left at_right
    (sub_nonneg.mpr (show r/2 ≤ 1 by linarith [hr.2]))
    (div_nonneg hr.1 (by norm_num : (0 : ℝ) ≤ 2))
    (show 1-r/2+r/2=1 by ring)
  convert interpolated using 1
  fin_cases i <;> simp [endpoint, band, rotate, Prod.smul_mk] <;> ring_nf <;> trivial

theorem original_hefty : hefty (convexHull ℝ initial) := by
  intro f g h hf hg hh _ cover
  let F : ℝ → ℝ := fun x => f x + g x + h x
  have hF : IntervalIntegrable F volume 0 13 := (hf.add hg).add hh
  have hsmall : 1 ≤ ∫ x in (0 : ℝ)..1, F x := by
    have h := integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
      (_root_.intervalIntegrable_const (c := (1 : ℝ))) (stripIntegrable hF (by norm_num)
      (by norm_num) (by norm_num)) (fun x hx => cover (x,x,x) (smallDiagonal x hx))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using h
  have hband (k : Fin 4) :
      let b : ℝ := k.val
      6 ≤ (1/2 : ℝ)*(∫ x in (1 : ℝ)..5, F x) +
        (∫ x in (5+2*b)..(7+2*b), F x) + ∫ x in (11-2*b)..(13-2*b), F x := by
    let b : ℝ := k.val
    have hb0 : 0 ≤ b := by positivity
    have hb3 : b ≤ 3 := by
      change (k.val : ℝ) ≤ 3
      exact_mod_cast Nat.le_of_lt_succ k.isLt
    change 6 ≤ (1/2 : ℝ)*(∫ x in (1 : ℝ)..5, F x) +
      (∫ x in (5+2*b)..(7+2*b), F x) + ∫ x in (11-2*b)..(13-2*b), F x
    have f1 := ((stripIntegrable hF (a := 1) (b := 5) (by norm_num)
      (by norm_num) (by norm_num)).comp_add_left 1).comp_mul_left 2
    have f1' : IntervalIntegrable (fun r => F (1+2*r)) volume 0 2 := by norm_num at f1 ⊢; exact f1
    have f2 := (stripIntegrable hF (a := 5+2*b) (b := 7+2*b) (by linarith)
      (by linarith) (by linarith)).comp_add_left (5+2*b)
    have f3 := (stripIntegrable hF (a := 11-2*b) (b := 13-2*b) (by linarith)
      (by linarith) (by linarith)).comp_add_left (11-2*b)
    have f2' : IntervalIntegrable (fun r => F (5+2*b+r)) volume 0 2 := by
      convert f2 using 1 <;> ring
    have f3' : IntervalIntegrable (fun r => F (11-2*b+r)) volume 0 2 := by
      convert f3 using 1 <;> ring
    have hbound : ∀ r ∈ Icc (0 : ℝ) 2,
        3 ≤ F (1+2*r) + F (5+2*b+r) + F (11-2*b+r) := by
      intro r hr
      have h1 := cover _ (band_membership k 0 r hr)
      have h2 := cover _ (band_membership k 1 r hr)
      have h3 := cover _ (band_membership k 2 r hr)
      simp [band, rotate] at h1 h2 h3
      dsimp [F, b]
      linarith
    have hi := integral_mono_on (show (0 : ℝ) ≤ 2 by norm_num)
      (_root_.intervalIntegrable_const (c := (3 : ℝ))) ((f1'.add f2').add f3') hbound
    rw [intervalIntegral.integral_add (f1'.add f2') f3', intervalIntegral.integral_add f1' f2',
      intervalIntegral.integral_comp_add_mul F (show (2 : ℝ) ≠ 0 by norm_num) 1,
      intervalIntegral.integral_comp_add_left F, intervalIntegral.integral_comp_add_left F] at hi
    norm_num [smul_eq_mul] at hi
    convert hi using 1
    ring_nf
  have hb0 := hband 0
  have hb1 := hband 1
  have hb2 := hband 2
  have hb3 := hband 3
  norm_num at hb0 hb1 hb2 hb3
  have h57 := adjacent hF (a := 5) (b := 7) (c := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h59 := adjacent hF (a := 5) (b := 9) (c := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h511 := adjacent hF (a := 5) (b := 11) (c := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 := adjacent hF (a := 1) (b := 5) (c := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h01 := adjacent hF (a := 0) (b := 1) (c := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlarge : 12 ≤ ∫ x in (1 : ℝ)..13, F x := by linarith
  have hall : 13 ≤ ∫ x in (0 : ℝ)..13, F x := by linarith
  simpa only [F, intervalIntegral.integral_add (hf.add hg) hh,
    intervalIntegral.integral_add hf hg] using hall

noncomputable def coveringFunction (x : ℝ) : ℝ := (8 - |x - 5|) / 14

theorem covering_integral : (∫ x in (0 : ℝ)..13, coveringFunction x) = 17/4 := by
  have hcont : Continuous coveringFunction := by unfold coveringFunction; fun_prop
  rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 5) (hcont.intervalIntegrable 5 13)]
  have hleft : (∫ x in (0 : ℝ)..5, coveringFunction x) = ∫ x in (0 : ℝ)..5, (x+3)/14 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (show (0 : ℝ) ≤ 5 by norm_num)] at hx
    unfold coveringFunction
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  have hright : (∫ x in (5 : ℝ)..13, coveringFunction x) = ∫ x in (5 : ℝ)..13, (13-x)/14 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (show (5 : ℝ) ≤ 13 by norm_num)] at hx
    unfold coveringFunction
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    ring
  rw [hleft, hright]
  have hx05 : IntervalIntegrable (fun x : ℝ => x) volume 0 5 :=
    continuous_id.intervalIntegrable 0 5
  have hx513 : IntervalIntegrable (fun x : ℝ => x) volume 5 13 :=
    continuous_id.intervalIntegrable 5 13
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_add hx05 (_root_.intervalIntegrable_const (c := (3 : ℝ))),
    intervalIntegral.integral_sub (_root_.intervalIntegrable_const (c := (13 : ℝ))) hx513]
  norm_num [smul_eq_mul]

theorem covering_nonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 13) :
    0 ≤ coveringFunction x := by
  unfold coveringFunction
  have habs : |x-5| ≤ 8 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  linarith

theorem covering_covers_split (p : Point) (hp : p ∈ convexHull ℝ split) :
    1 ≤ coveringFunction p.1 + coveringFunction p.2.1 + coveringFunction p.2.2 := by
  have inside : split ⊆ ballInCube := union_subset original_nonzero_mem_body splinters_mem
  have hcost := (convexHull_min inside convex_body hp).2
  unfold cost at hcost
  unfold coveringFunction
  linarith

theorem split_not_hefty : ¬ hefty (convexHull ℝ split) := by
  intro h
  have hc : Continuous coveringFunction := by unfold coveringFunction; fun_prop
  have hi : IntervalIntegrable coveringFunction volume 0 13 := hc.intervalIntegrable 0 13
  have hbad := h coveringFunction coveringFunction coveringFunction hi hi hi
    (fun x hx => ⟨covering_nonneg x hx, covering_nonneg x hx, covering_nonneg x hx⟩)
    covering_covers_split
  rw [covering_integral] at hbad
  norm_num at hbad

theorem corner_splitting_counterexample :
    initial ⊆ cube ∧ (0 : Point) ∈ initial ∧
      hefty (convexHull ℝ initial) ∧ ¬ hefty (convexHull ℝ split) := by
  refine ⟨?_, mem_insert _ _, original_hefty, split_not_hefty⟩
  intro p hp
  rcases mem_insert_iff.mp hp with rfl | hw
  · norm_num [cube]
  · rcases mem_insert_iff.mp hw with rfl | ⟨i, rfl⟩
    · norm_num [cube]
    · exact (endpoint_mem_body i).1

theorem measurable_corner_splitting_counterexample :
    initial ⊆ cube ∧ (0 : Point) ∈ initial ∧
      measurableHefty 13 (convexHull ℝ initial) ∧ ¬ measurableHefty 13 (convexHull ℝ split) := by
  obtain ⟨inside, corner, before, after⟩ := corner_splitting_counterexample
  have equivalent (S : Set Point) : hefty S ↔ measurableHefty 13 S :=
    intervalHefty_iff_measurable (by norm_num)
  exact ⟨inside, corner, (equivalent _).mp before, fun h => after ((equivalent _).mpr h)⟩

#print axioms measurable_corner_splitting_counterexample

end FractionalPlanks
