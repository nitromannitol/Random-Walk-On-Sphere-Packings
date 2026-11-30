import SpherePackings.Support.Voronoi.GridRounding
import SpherePackings.Support.Voronoi.GridCount

/-!
# The radius-two test in high dimensions

The counterexample following the proof of Lemma 5.1 in the corrected paper
(`rw-spheres-corrected.tex:1800-1815`).
-/

open Metric
open scoped BigOperators

namespace SpherePackings.Voronoi

/-- The site used in the counterexample to the radius-two test. -/
noncomputable def radiusTwoSite (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => if i.val = 0 then -1 / 100 else 1 / 2)

/-- The point at distance `5√d` from the site in the first coordinate direction. -/
noncomputable def radiusTwoPoint (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  radiusTwoSite d + WithLp.toLp 2 (fun i => if i.val = 0 then 5 * Real.sqrt d else 0)

/-- The open set used in the counterexample. -/
noncomputable def radiusTwoRegion (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ball (radiusTwoSite d) (1 / 1000)

/-- The site set consists of the distinguished site and every tested grid point. -/
noncomputable def radiusTwoSites (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {radiusTwoSite d} ∪ (grid 1 ∩ cthickening 2 (radiusTwoRegion d))

private lemma integer_half_sq (n : ℤ) : (1 / 4 : ℝ) ≤ ((n : ℝ) - 1 / 2) ^ 2 := by
  have hn : n ≤ 0 ∨ 1 ≤ n := by omega
  rcases hn with hn | hn
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith [sq_nonneg (n : ℝ)]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℝ) - 1)]

private lemma radiusTwo_tail_sq {d : ℕ} (hd : 1 ≤ d)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ∈ grid 1) :
    ((d : ℝ) - 1) / 4 + (g ⟨0, hd⟩ + 1 / 100) ^ 2 ≤
      dist g (radiusTwoSite d) ^ 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hcoord : ∀ i ∈ Finset.univ.erase i₀,
      (1 / 4 : ℝ) ≤ (g i - radiusTwoSite d i) ^ 2 := by
    intro i hi
    have hi' : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hval : i.val ≠ 0 := by
      intro h
      apply hi'
      apply Fin.ext
      simpa [i₀] using h
    obtain ⟨n, hn⟩ := hg i
    simp only [one_mul] at hn
    simpa [radiusTwoSite, hval, hn] using integer_half_sq n
  have hsum := Finset.sum_le_sum hcoord
  have hcard : (∑ _i ∈ Finset.univ.erase i₀, (1 / 4 : ℝ)) =
      ((d : ℝ) - 1) / 4 := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
    ring
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i : Fin d => (g i - radiusTwoSite d i) ^ 2) (Finset.mem_univ i₀)
  rw [dist_sq_eq_sum, ← hsplit]
  rw [hcard] at hsum
  have hfirst : (g i₀ - radiusTwoSite d i₀) ^ 2 = (g i₀ + 1 / 100) ^ 2 := by
    simp [radiusTwoSite, i₀]
    ring
  rw [hfirst]
  simpa [add_comm] using add_le_add_right hsum ((g i₀ + 1 / 100) ^ 2)

private lemma radiusTwo_distance_difference {d : ℕ} (hd : 1 ≤ d)
    (g : EuclideanSpace ℝ (Fin d)) :
    dist g (radiusTwoPoint d) ^ 2 - dist (radiusTwoSite d) (radiusTwoPoint d) ^ 2 =
      dist g (radiusTwoSite d) ^ 2 -
        10 * Real.sqrt d * (g ⟨0, hd⟩ + 1 / 100) := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [dist_sq_eq_sum, dist_sq_eq_sum, dist_sq_eq_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin d,
      (g i - radiusTwoPoint d i) ^ 2 -
          (radiusTwoSite d i - radiusTwoPoint d i) ^ 2 =
        (g i - radiusTwoSite d i) ^ 2 -
          if i = i₀ then 10 * Real.sqrt d * (g i₀ + 1 / 100) else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst i
      simp [radiusTwoPoint, radiusTwoSite, i₀]
      ring
    · have hval : i.val ≠ 0 := by
        intro h
        apply hi
        apply Fin.ext
        simpa [i₀] using h
      simp [radiusTwoPoint, hval, hi]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp [i₀]

private lemma radiusTwo_distance {d : ℕ} (hd : 1 ≤ d) :
    dist (radiusTwoSite d) (radiusTwoPoint d) = 5 * Real.sqrt d := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hsq : dist (radiusTwoSite d) (radiusTwoPoint d) ^ 2 =
      (5 * Real.sqrt d) ^ 2 := by
    rw [dist_sq_eq_sum, Finset.sum_eq_single i₀]
    · simp [radiusTwoPoint, radiusTwoSite, i₀]
    · intro i _ hi
      have hval : i.val ≠ 0 := by
        intro h
        apply hi
        apply Fin.ext
        simpa [i₀] using h
      simp [radiusTwoPoint, hval]
    · simp
  have hnonneg := dist_nonneg (x := radiusTwoSite d) (y := radiusTwoPoint d)
  have hroot := Real.sqrt_nonneg (d : ℝ)
  nlinarith

private lemma radiusTwo_tested_dist_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ cthickening 2 (radiusTwoRegion d)) :
    dist g (radiusTwoSite d) ≤ 2001 / 1000 := by
  have hsub : radiusTwoRegion d ⊆ cthickening (1 / 1000) {radiusTwoSite d} := by
    rw [cthickening_singleton _ (by norm_num)]
    exact ball_subset_closedBall
  have h := cthickening_cthickening_subset (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 1000) {radiusTwoSite d}
    (cthickening_subset_of_subset 2 hsub hg)
  rw [cthickening_singleton _ (by norm_num)] at h
  have hdist := mem_closedBall.mp h
  norm_num at hdist ⊢
  exact hdist

private lemma radiusTwo_tested_first_le {d : ℕ} (hd : 13 ≤ d)
    {g : EuclideanSpace ℝ (Fin d)}
    (hg : g ∈ grid 1 ∩ cthickening 2 (radiusTwoRegion d)) :
    g ⟨0, by omega⟩ ≤ 0 := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨n, hn⟩ := hg.1 ⟨0, hd1⟩
  simp only [one_mul] at hn
  have htail := radiusTwo_tail_sq hd1 hg.1
  have hdist := radiusTwo_tested_dist_le hg.2
  have hdist2 : dist g (radiusTwoSite d) ^ 2 ≤ (2001 / 1000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hdist 2
  have hd' : (13 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : n ≤ 0 := by
    by_contra h
    have hn1 : (1 : ℤ) ≤ n := by omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [hn] at htail
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hn0' : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
  simpa [hn] using hn0'

private lemma radiusTwoPoint_mem_cell {d : ℕ} (hd : 13 ≤ d) :
    radiusTwoPoint d ∈ cell (radiusTwoSites d) (radiusTwoSite d) := by
  have hd1 : 1 ≤ d := by omega
  intro g hg
  rcases hg with hg | hg
  · have : g = radiusTwoSite d := by simpa using hg
    subst g
    exact le_rfl
  · have hg0 := radiusTwo_tested_first_le hd hg
    have htail := radiusTwo_tail_sq hd1 hg.1
    have hdiff := radiusTwo_distance_difference hd1 g
    have hd' : (13 : ℝ) ≤ d := by exact_mod_cast hd
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hroot := Real.sqrt_nonneg (d : ℝ)
    have hrootle : Real.sqrt d ≤ d := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg ((d : ℝ) - 1)]
    obtain ⟨n, hn⟩ := hg.1 ⟨0, hd1⟩
    simp only [one_mul] at hn
    have hn0 : n ≤ 0 := by
      have : (n : ℝ) ≤ 0 := by simpa [hn] using hg0
      exact_mod_cast this
    have hdelta : 0 ≤ dist g (radiusTwoSite d) ^ 2 -
        10 * Real.sqrt d * (g ⟨0, hd1⟩ + 1 / 100) := by
      rcases eq_or_lt_of_le hn0 with hnzero | hnneg
      · have hgzero : g ⟨0, hd1⟩ = 0 := by simp [hn, hnzero]
        rw [hgzero] at htail ⊢
        nlinarith
      · have hnle : n ≤ -1 := by omega
        have hnle' : (n : ℝ) ≤ -1 := by exact_mod_cast hnle
        have hprod : 10 * Real.sqrt d * (g ⟨0, hd1⟩ + 1 / 100) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
          rw [hn]
          linarith
        nlinarith [sq_nonneg (dist g (radiusTwoSite d))]
    have hnonneg₁ := dist_nonneg (x := radiusTwoSite d) (y := radiusTwoPoint d)
    have hnonneg₂ := dist_nonneg (x := g) (y := radiusTwoPoint d)
    nlinarith

/-- The site set in the radius-two example is finite. -/
theorem radiusTwoSites_finite (d : ℕ) : (radiusTwoSites d).Finite := by
  have hU : Bornology.IsBounded (radiusTwoRegion d) := Metric.isBounded_ball
  obtain ⟨R, hR⟩ := (hU.cthickening (δ := 2)).subset_closedBall 0
  apply Set.Finite.union (Set.finite_singleton _)
  exact (finite_grid_inter_closedBall (d := d) (by norm_num : (0 : ℝ) < 1) R).subset
    (Set.inter_subset_inter_right _ hR)

/-- Every tested grid point is itself an occupant of every positive-radius test cube. -/
theorem radiusTwoSites_occupied (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ y ∈ grid 1 ∩ cthickening 2 (radiusTwoRegion d),
      (radiusTwoSites d ∩ cube y δ).Nonempty := by
  intro y hy
  refine ⟨y, Or.inr hy, ?_⟩
  intro j
  simpa only [sub_self, abs_zero] using hδ.le

/-- The radius-two test fails in every dimension at least thirteen, even for finite site sets. -/
theorem geometric_constraint_outer_two_counterexample {d : ℕ} (hd : 13 ≤ d) :
    IsOpen (radiusTwoRegion d) ∧ Bornology.IsBounded (radiusTwoRegion d) ∧
    (radiusTwoSites d).Finite ∧
    radiusTwoSite d ∈ radiusTwoSites d ∩ radiusTwoRegion d ∧
    (∀ δ : ℝ, 0 < δ → ∀ y ∈ grid 1 ∩ cthickening 2 (radiusTwoRegion d),
      (radiusTwoSites d ∩ cube y δ).Nonempty) ∧
    radiusTwoPoint d ∈ cell (radiusTwoSites d) (radiusTwoSite d) ∧
    4 * Real.sqrt d < dist (radiusTwoSite d) (radiusTwoPoint d) := by
  refine ⟨isOpen_ball, Metric.isBounded_ball, radiusTwoSites_finite d, ?_, ?_,
    radiusTwoPoint_mem_cell hd, ?_⟩
  · exact ⟨Or.inl rfl, mem_ball_self (by norm_num)⟩
  · exact fun _ hδ => radiusTwoSites_occupied d hδ
  · rw [radiusTwo_distance (by omega)]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hroot : 0 < Real.sqrt d := Real.sqrt_pos.2 hdpos
    linarith

end SpherePackings.Voronoi
