import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N50_2FinEst
import IGBlueprint.Lib.N37_4FinGrpClk
import IGBlueprint.Lib.N43_2FinCls

/-!
# 78.1, `AuxReads`: a path on an open half line, or on the line, as a curve with its clock
-/

set_option autoImplicit false
noncomputable section
attribute [-instance] IGBlueprint.curveTopology
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N78_Bax
open IGBlueprint
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_run)

/-- Two inverse strictly increasing changes of time between `A` and the unit interval. -/
structure Gauge (A : Set ℝ) (ρ σ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn ρ A
  maps : ∀ t ∈ A, ρ t ∈ Ioo (0:ℝ) 1 ∧ σ (ρ t) = t
  cont : ContinuousOn σ (Ioo 0 1)
  back : ∀ x ∈ Ioo (0:ℝ) 1, σ x ∈ A ∧ ρ (σ x) = x

theorem exists_gauge {A : Set ℝ} (h1 : IsOpen A) (h2 : ∀ t ∈ A, Iic t ⊆ A) (h3 : A.Nonempty) : ∃ ρ σ, Gauge A ρ σ := by
  by_cases hb : BddAbove A
  · set T := sSup A with hT
    have hA : A = Iio T := by
      ext t
      refine ⟨fun ht => ?_, fun ht => ?_⟩
      · obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 h1 t ht
        have : t + ε / 2 ∈ A := hs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
        exact lt_of_lt_of_le (by linarith) (le_csSup hb this)
      · obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup h3 ht
        exact h2 s hs hts.le
    refine ⟨fun t => Real.exp (t - T), fun x => T + Real.log x, fun a _ b _ hab => Real.exp_lt_exp.2 (by linarith), fun t ht => ?_, ?_, fun x hx => ?_⟩
    · rw [hA] at ht
      exact ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by have := mem_Iio.1 ht; linarith)⟩, by simp⟩
    · exact continuousOn_const.add (Real.continuousOn_log.mono fun x hx => hx.1.ne')
    · refine ⟨by rw [hA]; have := Real.log_neg hx.1 hx.2; show _ < T; linarith, ?_⟩
      show Real.exp (T + Real.log x - T) = x
      rw [add_sub_cancel_left, Real.exp_log hx.1]
  · have hA : A = univ := eq_univ_of_forall fun t => by
      obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.1 hb t
      exact h2 s hs hts.le
    subst hA
    have key : ∀ t : ℝ, Real.exp t / (1 + Real.exp t) = 1 - 1 / (1 + Real.exp t) := fun t => by
      have := Real.exp_pos t
      field_simp; ring
    refine ⟨fun t => Real.exp t / (1 + Real.exp t), fun x => Real.log (x / (1 - x)), fun a _ b _ hab => ?_, fun t _ => ?_, ?_, fun x hx => ?_⟩
    · show Real.exp a / (1 + Real.exp a) < Real.exp b / (1 + Real.exp b)
      rw [key, key]
      have h := Real.exp_lt_exp.2 hab
      have := one_div_lt_one_div_of_lt (show 0 < 1 + Real.exp a by have := Real.exp_pos a; linarith) (show 1 + Real.exp a < 1 + Real.exp b by linarith)
      linarith
    · have h := Real.exp_pos t
      refine ⟨⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
      show Real.log (Real.exp t / (1 + Real.exp t) / (1 - Real.exp t / (1 + Real.exp t))) = t
      rw [show Real.exp t / (1 + Real.exp t) / (1 - Real.exp t / (1 + Real.exp t)) = Real.exp t by field_simp; ring, Real.log_exp]
    · refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_) fun x hx => ?_
      · have := hx.2; show 1 - x ≠ 0; linarith
      · have := hx.2; exact (div_pos hx.1 (show (0:ℝ) < 1 - x by linarith)).ne'
    · refine ⟨mem_univ _, ?_⟩
      have h1 : 0 < 1 - x := by linarith [hx.2]
      show Real.exp (Real.log (x / (1 - x))) / (1 + Real.exp (Real.log (x / (1 - x)))) = x
      rw [Real.exp_log (div_pos hx.1 h1)]
      field_simp; ring

section
variable {A : Set ℝ} {ρ σ : ℝ → ℝ} (g : Gauge A ρ σ)
include g

theorem Gauge.lt_iff {t x : ℝ} (ht : t ∈ A) (hx : x ∈ Ioo (0:ℝ) 1) : ρ t < x ↔ t < σ x := by
  have h := g.mono.lt_iff_lt ht (g.back x hx).1
  rwa [(g.back x hx).2] at h

theorem Gauge.lt_iff' {t x : ℝ} (ht : t ∈ A) (hx : x ∈ Ioo (0:ℝ) 1) : x < ρ t ↔ σ x < t := by
  have h := g.mono.lt_iff_lt (g.back x hx).1 ht
  rwa [(g.back x hx).2] at h

/-- The path on the unit interval, with its two ends. -/
def path (σ : ℝ → ℝ) (f : ℝ → Sph) (p q : Sph) (x : ℝ) : Sph := if x ≤ 0 then p else if 1 ≤ x then q else f (σ x)

omit g in
theorem path_mid {f : ℝ → Sph} {p q : Sph} {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : path σ f p q x = f (σ x) := by
  unfold path; rw [ite_eq_right (not_le.2 hx.1), ite_eq_right (not_le.2 hx.2)]

theorem path_at {f : ℝ → Sph} {p q : Sph} {t : ℝ} (ht : t ∈ A) : path σ f p q (ρ t) = f t := by
  rw [path_mid (g.maps t ht).1, (g.maps t ht).2]

theorem path_cont {f : ℝ → Sph} {p q : Sph} (hA : ∀ t ∈ A, Iic t ⊆ A) (hne : A.Nonempty) (hf : ContinuousOn f A) (h0 : Tendsto f atBot (𝓝 p))
    (h1 : Tendsto f (late A) (𝓝 q)) : ContinuousOn (path σ f p q) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst h
    have e0 : path σ f p q 0 = p := ite_eq_left le_rfl
    intro S hS
    rw [e0] at hS
    obtain ⟨m, hm⟩ := mem_atBot_sets.1 (h0 hS)
    obtain ⟨a₀, ha₀⟩ := hne
    have ha : min a₀ m ∈ A := hA a₀ ha₀ (mem_Iic.2 (min_le_left _ _))
    refine mem_map.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (g.maps _ ha).1.1)) fun x hx => ?_)
    show path σ f p q x ∈ S
    rcases le_or_gt x 0 with h | h
    · rw [show path σ f p q x = p from ite_eq_left h]; exact mem_of_mem_nhds hS
    · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨h, lt_trans hx (g.maps _ ha).1.2⟩
      rw [path_mid hx']
      exact hm _ (((g.lt_iff' ha hx').1 hx).le.trans (min_le_right _ _))
  rcases hx.2.eq_or_lt with h' | h'
  · subst h'
    have e1 : path σ f p q 1 = q := by unfold path; rw [ite_eq_right (not_le.2 one_pos), ite_eq_left le_rfl]
    intro S hS
    rw [e1] at hS
    obtain ⟨a, ha, h2⟩ := (N43_2Fin.mem_late hne).1 (h1 hS)
    refine mem_map.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (g.maps _ ha).1.2)) fun x hx => ?_)
    show path σ f p q x ∈ S
    rcases le_or_gt 1 x with h | h
    · rw [show path σ f p q x = q by unfold path; rw [ite_eq_right (not_le.2 (one_pos.trans_le h)), ite_eq_left h]]; exact mem_of_mem_nhds hS
    · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (g.maps _ ha).1.1 hx, h⟩
      rw [path_mid hx']
      exact h2 ⟨(g.back x hx').1, (g.lt_iff ha hx').1 hx⟩
  · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨h, h'⟩
    have h2 : ContinuousOn (fun x => f (σ x)) (Ioo 0 1) := hf.comp g.cont fun x hx => (g.back x hx).1
    refine ((h2.continuousAt (Ioo_mem_nhds h h')).congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h h'] with y hy using (path_mid hy).symm

omit g in
theorem path_zero {f : ℝ → Sph} {p q : Sph} : path σ f p q 0 = p := ite_eq_left le_rfl

omit g in
theorem path_one {f : ℝ → Sph} {p q : Sph} : path σ f p q 1 = q := by unfold path; rw [ite_eq_right (not_le.2 one_pos), ite_eq_left le_rfl]

theorem path_moves {f : ℝ → Sph} {p q : Sph} (hm : ∀ a b, b ∈ A → a < b → ∃ c ∈ Icc a b, f c ≠ f a) (hA : ∀ t ∈ A, Iic t ⊆ A) :
    N37_4Fin.Moves (path σ f p q) := by
  intro a b ha hab hb
  have h1 : (2 * a + b) / 3 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 : (a + 2 * b) / 3 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨m1, r1⟩ := g.back _ h1
  obtain ⟨m2, r2⟩ := g.back _ h2
  have h3 : σ ((2 * a + b) / 3) < σ ((a + 2 * b) / 3) := by
    rw [← g.lt_iff m1 h2, r1]; linarith
  obtain ⟨c, hc, hne⟩ := hm _ _ m2 h3
  have hcA : c ∈ A := hA _ m2 hc.2
  have e1 : path σ f p q (ρ c) = f c := path_at g hcA
  have e2 : path σ f p q ((2 * a + b) / 3) = f (σ ((2 * a + b) / 3)) := path_mid h1
  have k1 : (2 * a + b) / 3 ≤ ρ c := by have := g.mono.monotoneOn m1 hcA hc.1; rwa [r1] at this
  have k2 : ρ c ≤ (a + 2 * b) / 3 := by have := g.mono.monotoneOn hcA m2 hc.2; rwa [r2] at this
  by_cases h : f c = path σ f p q a
  · refine ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    rw [e2, ← h]; exact hne.symm
  · exact ⟨ρ c, ⟨by linarith, by linarith⟩, by rw [e1]; exact h⟩

/-- **The clock of a path.** -/
theorem path_clock {f : ℝ → Sph} {p q : Sph} (hA : ∀ t ∈ A, Iic t ⊆ A) (hne : A.Nonempty) (hf : ContinuousOn f A) (h0 : Tendsto f atBot (𝓝 p))
    (h1 : Tendsto f (late A) (𝓝 q)) (hm : ∀ a b, b ∈ A → a < b → ∃ c ∈ Icc a b, f c ≠ f a) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ A ∧ ContinuousOn ψ A ∧ ψ '' A = Ioo 0 1 ∧ ∀ t ∈ A, (Curve.ofFun (path σ f p q)).run (ψ t) = f t := by
  have hc := path_cont g hA hne hf h0 h1
  obtain ⟨φ, hφ⟩ := exists_clocked hc
  have hs := hφ.strict (path_moves g hm hA)
  have hI : ∀ x ∈ Ioo (0:ℝ) 1, x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmono : StrictMonoOn (φ ∘ ρ) A := fun a ha b hb hab => hs (hI _ (g.maps a ha).1) (hI _ (g.maps b hb).1) (g.mono ha hb hab)
  have him : (φ ∘ ρ) '' A = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have := (g.maps t ht).1
      have a1 := hs z (hI _ this) this.1
      have a2 := hs (hI _ this) o this.2
      rw [hφ.zero] at a1; rw [hφ.one] at a2
      exact ⟨a1, a2⟩
    · intro hx
      obtain ⟨u, hu, rfl⟩ := hφ.surj (hI _ hx)
      have hu' : u ∈ Ioo (0:ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩
        · rw [← h, hφ.zero] at hx; exact lt_irrefl _ hx.1
        · rw [h, hφ.one] at hx; exact lt_irrefl _ hx.2
      exact ⟨σ u, (g.back u hu').1, by show φ (ρ (σ u)) = φ u; rw [(g.back u hu').2]⟩
  refine ⟨φ ∘ ρ, hmono, ?_, him, fun t ht => ?_⟩
  · intro t ht
    have hoc : A.OrdConnected := ⟨fun a _ b hb c hc => hA b hb hc.2⟩
    by_cases hmx : ∃ b ∈ A, t < b
    · obtain ⟨b, hb, htb⟩ := hmx
      have hn : A ∈ 𝓝 t := mem_of_superset (Iio_mem_nhds htb) fun s hs => hA b hb (mem_Iic.2 (le_of_lt hs))
      refine (hmono.continuousAt_of_image_mem_nhds hn ?_).continuousWithinAt
      rw [him]; exact isOpen_Ioo.mem_nhds (him ▸ mem_image_of_mem _ ht)
    · exfalso
      push Not at hmx
      obtain ⟨x, h1x, h2x⟩ := exists_between (g.maps t ht).1.2
      have hx : x ∈ Ioo (0:ℝ) 1 := ⟨(g.maps t ht).1.1.trans h1x, h2x⟩
      exact absurd ((g.lt_iff ht hx).1 h1x) (not_lt.2 (hmx _ (g.back x hx).1))
  · show (Curve.ofFun (path σ f p q)).run (φ (ρ t)) = f t
    rw [hφ.run _ (hI _ (g.maps t ht).1), path_at g ht]

end

end IGBlueprint.Lib.N78_Bax
