import FractionalPlanks

open Set MeasureTheory intervalIntegral
open scoped Interval ENNReal NNReal

namespace FractionalPlanks

private noncomputable def scaling (s : ℝ) : Point →ₗ[ℝ] Point :=
  LinearMap.lsmul ℝ Point s

private theorem scaled_hefty {a s : ℝ} (hs : 0 < s) {S : Set Point}
    (hS : intervalHefty a S) : intervalHefty (s * a) (scaling s '' S) := by
  intro f g h hf hg hh hn cover
  have integrable (k : ℝ → ℝ) (hk : IntervalIntegrable k volume 0 (s * a)) :
      IntervalIntegrable (fun x => k (s * x)) volume 0 a := by
    simpa only [zero_div, mul_div_cancel_left₀ _ hs.ne'] using hk.comp_mul_left s
  have argument_mem (x : ℝ) (hx : x ∈ Icc 0 a) : s * x ∈ Icc 0 (s * a) :=
    ⟨mul_nonneg hs.le hx.1, mul_le_mul_of_nonneg_left hx.2 hs.le⟩
  have hbound := hS (fun x => f (s * x)) (fun x => g (s * x)) (fun x => h (s * x))
    (integrable f hf) (integrable g hg) (integrable h hh) (fun x hx => hn _ (argument_mem x hx))
    (fun p hp => cover (scaling s p) (mem_image_of_mem _ hp))
  have scaled_integral (k : ℝ → ℝ) :
      (∫ x in (0 : ℝ)..a, k (s * x)) = (∫ x in (0 : ℝ)..(s * a), k x) / s := by
    rw [integral_comp_mul_left k hs.ne', mul_zero, smul_eq_mul, div_eq_inv_mul]
  rw [scaled_integral, scaled_integral, scaled_integral, ← add_div, ← add_div] at hbound
  simpa only [mul_comm a s] using (le_div_iff₀ hs).mp hbound

private theorem scaled_hefty_iff {a s : ℝ} (hs : 0 < s) (S : Set Point) :
    intervalHefty (s * a) (scaling s '' S) ↔ intervalHefty a S := by
  refine ⟨fun h => ?_, scaled_hefty hs⟩
  have hback := scaled_hefty (inv_pos.mpr hs) h
  rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, image_image] at hback
  have restore : (fun p => scaling s⁻¹ (scaling s p)) = id := by
    funext p
    change s⁻¹ • (s • p) = p
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rwa [restore, image_id] at hback

private noncomputable def shrink : Point →ₗ[ℝ] Point := scaling (1 / 13)

def unitCube : Set Point :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2.1 ∈ Icc 0 1 ∧ p.2.2 ∈ Icc 0 1}

noncomputable def unitInitial : Set Point := shrink '' initial

theorem unitInitial_finite : unitInitial.Finite := initial_finite.image _

def unitSplinters : Set Point :=
  {p | p = (5/13, 0, 0) ∨ p = (0, 5/13, 0) ∨ p = (0, 0, 5/13)}

noncomputable def unitSplit : Set Point := (unitInitial \ {0}) ∪ unitSplinters

private theorem shrink_splinters : shrink '' splinters = unitSplinters := by
  have h1 : shrink (5, 0, 0) = (5/13, 0, 0) := by norm_num [shrink, scaling, Prod.smul_mk]
  have h2 : shrink (0, 5, 0) = (0, 5/13, 0) := by norm_num [shrink, scaling, Prod.smul_mk]
  have h3 : shrink (0, 0, 5) = (0, 0, 5/13) := by norm_num [shrink, scaling, Prod.smul_mk]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl | rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, h1⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨_, Or.inr (Or.inr rfl), h3⟩

private theorem shrink_split : shrink '' split = unitSplit := by
  have injectiveShrink : Function.Injective shrink := smul_right_injective Point (by norm_num)
  simp only [split, unitSplit, unitInitial, image_union, Set.image_diff injectiveShrink,
    image_singleton, LinearMap.map_zero, shrink_splinters]

/-- A counterexample to Conjecture 6.4 of Aharoni, Holzman, Krivelevich and
Meshulam, in the paper's unit-cube normalization, with arbitrary measurable
real-valued fractional covers. -/
theorem unit_cube_corner_splitting_counterexample :
    unitInitial ⊆ unitCube ∧ (0 : Point) ∈ unitInitial ∧
    measurableHefty 1 (convexHull ℝ unitInitial) ∧
    ¬measurableHefty 1 (convexHull ℝ unitSplit) := by
  obtain ⟨inside, corner, before, after⟩ := corner_splitting_counterexample
  have scaled (S : Set Point) :
      measurableHefty 1 (convexHull ℝ (shrink '' S)) ↔ hefty (convexHull ℝ S) := by
    rw [← intervalHefty_iff_measurable (by norm_num), ← shrink.image_convexHull]
    have equiv := scaled_hefty_iff (a := 13) (s := 1 / 13) (by norm_num) (convexHull ℝ S)
    norm_num at equiv
    exact equiv
  refine ⟨?_, ⟨0, corner, shrink.map_zero⟩, (scaled _).mpr before, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have ⟨hx, hy, hz⟩ := inside hp
    have bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 13) : (1/13)*t ∈ Icc 0 1 := by
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨bounds _ hx, bounds _ hy, bounds _ hz⟩
  · rw [← shrink_split]
    exact fun h => after ((scaled _).mp h)

/-- The infimum of the widths of fractional covers in the unit cube. -/
noncomputable def unitCoverNumber (S : Set Point) : ℝ≥0∞ :=
  sInf {w | ∃ f g h : ℝ → ℝ,
    AEMeasurable f (volume.restrict (Ioc (0 : ℝ) 1)) ∧
    AEMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)) ∧
    AEMeasurable h (volume.restrict (Ioc (0 : ℝ) 1)) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x ∧ 0 ≤ g x ∧ 0 ≤ h x) ∧
    (∀ p ∈ S, 1 ≤ f p.1 + g p.2.1 + h p.2.2) ∧
    w = width 1 f + width 1 g + width 1 h}

private theorem unitCoverNumber_of_hefty {S : Set Point} (hS : measurableHefty 1 S) :
    unitCoverNumber S = 1 := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨fun _ => 1, fun _ => 0, fun _ => 0, aemeasurable_const, aemeasurable_const,
      aemeasurable_const, fun _ _ => by norm_num, fun _ _ => by norm_num, ?_⟩
    simp [width, Real.volume_Ioc]
  · apply le_sInf
    rintro _ ⟨f, g, h, hf, hg, hh, hn, hcover, rfl⟩
    simpa only [ENNReal.ofReal_one] using hS f g h hf hg hh hn hcover

private theorem split_cover_width : unitCoverNumber (convexHull ℝ unitSplit) ≤ 51 / 52 := by
  let f : ℝ → ℝ := fun x => coveringFunction (13 * x)
  have hc : Continuous f := by dsimp [f, coveringFunction]; fun_prop
  have hn (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ f x := by
    exact covering_nonneg _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hw : width 1 f = 17 / 52 := by
    rw [← ofReal_integral_eq_width (by norm_num) (hc.intervalIntegrable 0 1) hn]
    change ENNReal.ofReal (∫ x in (0 : ℝ)..1, coveringFunction (13 * x)) = 17 / 52
    rw [integral_comp_mul_left coveringFunction (by norm_num : (13 : ℝ) ≠ 0)]
    simp only [mul_zero, mul_one, smul_eq_mul, covering_integral]
    norm_num [← ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos]
  have cover (p : Point) (hp : p ∈ convexHull ℝ unitSplit) :
      1 ≤ f p.1 + f p.2.1 + f p.2.2 := by
    rw [← shrink_split, ← shrink.image_convexHull] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have cancel (x : ℝ) : 13 * ((1 / 13) * x) = x := by ring
    change 1 ≤ coveringFunction (13 * ((1 / 13) * q.1)) +
      coveringFunction (13 * ((1 / 13) * q.2.1)) + coveringFunction (13 * ((1 / 13) * q.2.2))
    simpa only [cancel] using covering_covers_split q hq
  apply sInf_le
  refine ⟨f, f, f, hc.measurable.aemeasurable, hc.measurable.aemeasurable,
    hc.measurable.aemeasurable, fun x hx => ⟨hn x hx, hn x hx, hn x hx⟩, cover, ?_⟩
  rw [hw]
  have rational : (51 / 52 : ℝ≥0) = 17 / 52 + 17 / 52 + 17 / 52 := by
    apply NNReal.eq
    norm_num
  simpa [ENNReal.coe_div (show (52 : ℝ≥0) ≠ 0 by norm_num)] using
    congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) rational

theorem conjecture_6_4_counterexample :
    unitInitial.Finite ∧ unitInitial ⊆ unitCube ∧ (0 : Point) ∈ unitInitial ∧
    unitCoverNumber (convexHull ℝ unitInitial) = 1 ∧
    unitCoverNumber (convexHull ℝ unitSplit) ≤ 51 / 52 := by
  obtain ⟨inside, corner, before, _⟩ := unit_cube_corner_splitting_counterexample
  exact ⟨unitInitial_finite, inside, corner, unitCoverNumber_of_hefty before, split_cover_width⟩

#print axioms conjecture_6_4_counterexample

end FractionalPlanks
