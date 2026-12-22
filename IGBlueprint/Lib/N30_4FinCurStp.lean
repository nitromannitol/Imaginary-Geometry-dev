import IGBlueprint.Lib.N30_4FinCurHit

/-!
# Node 30.4: the two stops of one ray

`sg`: a fixed time, or the exit from the window of level `k`. `tT`: after `sg`, the exit from a ball, or from the window of
level `k`. `geo1`, `geo2`: the runs with one and with two requests at these stops are geometric. `rd_sg`, `rd_tT`: whether the
stops come before a time is read from the ray up to this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray)
  (i : Fin n) (k : ℕ) (s₀ ρ : ℝ) (c : ℂ)

/-- The exit from the window of level `k`. -/
def En (d : Survey n) (γ : Ω → Fin n → Ray) (i : Fin n) (k : ℕ) (x : Ω) : ℝ :=
  Ray.endTime (around d.b.U (d.z i)) (γ x i) k

/-- The first stop. -/
def sg (d : Survey n) (γ : Ω → Fin n → Ray) (i : Fin n) (k : ℕ) (s₀ : ℝ) (x : Ω) : ℝ := min s₀ (En d γ i k x)

/-- The second stop. -/
def tT (d : Survey n) (γ : Ω → Fin n → Ray) (i : Fin n) (k : ℕ) (s₀ ρ : ℝ) (c : ℂ) (x : Ω) : ℝ :=
  tx (γ x i k) (sg d γ i k s₀ x) (En d γ i k x) ρ (d.z i - c)

def run0 : SurveyRun d 0 Ω := ⟨h, γ, fun _ => Fin.elim0⟩

def run1 : SurveyRun d 1 Ω := snocRun (run0 h γ) (fun _ => i) fun x => .cut (sg d γ i k s₀ x)

def run2 : SurveyRun d 2 Ω := snocRun (run1 h γ i k s₀) (fun _ => i) fun x => .cut (tT d γ i k s₀ ρ c x)

variable {h γ i k s₀ ρ c}

omit [MeasurableSpace Ω] in
theorem sg_le (x : Ω) : sg d γ i k s₀ x ≤ En d γ i k x := min_le_right _ _

omit [MeasurableSpace Ω] in
theorem tT_le (x : Ω) : tT d γ i k s₀ ρ c x ≤ En d γ i k x := tx_le (sg_le x)

theorem ae_rays' (hs : d.samples P h γ) : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i) := (N30_2FinG.ae_rays hs).2

theorem en_eq {p : Seed} {V : Window} {g : Ray} (hg : Rg p V g) (k : ℕ) : xt V (exhauster V k) g = Ray.endTime V g k := by
  have hW := (hg.ex.1 k).1
  rw [← xt_eq hg hW, hg.stop_eq hW.1 hW.2.2 subset_rfl]
  exact (hg.adm k).exitTime_restrict hW.1 subset_rfl

theorem geo0 (hs : d.samples P h γ) : Geo P (run0 h γ) :=
  ⟨hs, ⟨aemeasurable_const' (ae_of_all _ fun _ => ae_of_all _ fun _ => Subsingleton.elim _ _), fun j => j.elim0⟩,
    ae_of_all _ fun _ j => j.elim0⟩

/-- The exit from the window of level `k` is read from the ray up to a time after it. -/
theorem rd_en [NeZero n] {m : ℕ} {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (t : ℝ) :
    Rd P (snocRun r (fun _ => i) fun _ => .cut t).Z {x | En d r.γ i k x ≤ t} := by
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  obtain ⟨x, hx⟩ := (have := hs.2.2.2.2.1; (ae_rays' hs).exists)
  have h1 := rd_exit (P := P) (r := r) (l := fun _ => i) (W := fun k j => exhauster (around d.b.U (d.z j)) k)
    (ae_rays' hs) (fun k j => ((hx j).ex.1 k).1) k t
  refine h1.congr ?_
  filter_upwards [ae_rays' hs] with y hy
  show xt _ _ _ ≤ t ↔ Ray.endTime _ _ _ ≤ t
  rw [en_eq (hy i)]

theorem ae_live (_hs : d.samples P h γ) {v : Ω → ℝ} (hv : ∀ x, v x ≤ En d γ i k x) :
    ∀ᵐ x ∂P, (RayCut.cut (v x)).valid (around d.b.U (d.z i)) (γ x i) := ae_of_all _ fun x => ⟨k, hv x⟩

theorem kn1 [NeZero n] (hs : d.samples P h γ) : Kn P (run0 h γ) (fun _ => i) fun x => .cut (sg d γ i k s₀ x) := by
  refine ⟨⟨(geo0 hs).meas, fun _ => i, measurable_const, ae_of_all _ fun _ => rfl⟩,
    (Rd.const False).congr (ae_of_all _ fun x => by simp), fun t => ?_, ae_of_all _ fun x => by simp, ae_live hs sg_le⟩
  by_cases h0 : s₀ ≤ t
  · refine (Rd.const True).congr (ae_of_all _ fun x => iff_of_true trivial (Or.inr ?_))
    exact (min_le_left _ _).trans h0
  · refine (rd_en (i := i) (k := k) (r := run0 h γ) hs t).congr (ae_of_all _ fun x => ?_)
    show En d γ i k x ≤ t ↔ Bef (.cut (sg d γ i k s₀ x)) t
    simp only [Bef, reduceCtorEq, false_or, tcv, sg, min_le_iff, h0]

theorem geo1 [NeZero n] (hs : d.samples P h γ) : Geo P (run1 h γ i k s₀) := (kn1 hs).geo (geo0 hs)

theorem kn2 [NeZero n] (hs : d.samples P h γ) : Kn P (run1 h γ i k s₀) (fun _ => i) fun x => .cut (tT d γ i k s₀ ρ c x) := by
  refine ⟨⟨(geo1 hs).meas, fun _ => i, measurable_const, ae_of_all _ fun _ => rfl⟩,
    (Rd.const False).congr (ae_of_all _ fun x => by simp), fun t => ?_, ae_of_all _ fun x => by simp, ae_live hs tT_le⟩
  set R := snocRun (run1 h γ i k s₀) (fun _ => i) fun _ => .cut t with hR
  -- the hitting event, read from the two entries
  let F : Reports n → ℝ × ℝ × PlaneRay := fun M => (tcv (entry M 0).2.1, tcv (entry M 1).2.1, (entry M 1).2.2.2 k)
  have hF : Measurable F := by
    have h1 : ∀ j, Measurable fun M : Reports n => entry M j := fun j => measurable_entry j
    exact (measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp (h1 0)))).prodMk
      ((measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp (h1 1)))).prodMk
        ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (h1 1))))))
  have hHit : Rd P R.Z {x | sg d γ i k s₀ x ≤ t ∧ ∃ v ∈ Icc (sg d γ i k s₀ x) t, ρ ≤ ‖(γ x i k).η v + (d.z i - c)‖} := by
    refine ⟨F ⁻¹' Hits ρ (d.z i - c), hF (measurableSet_hits _ _), ?_⟩
    filter_upwards [ae_rays' hs] with x hx
    have hG : γ x i k ∈ Good := ((hx i).adm k).good
    have e0 : (entry (R.Z x) 0).2.1 = .cut (sg d γ i k s₀ x) := by
      have := entry_run R x 0
      rw [show ((0 : Fin 2) : ℕ) = 0 from rfl] at this
      rw [this]; rfl
    obtain ⟨j, hj, -⟩ := rep1_cut (U := d.b.U) (z := d.z) (r := γ x) (i := i) (b := false) t 0
    have e1 : entry (R.Z x) 1 = (i, .cut t, false, fun k => ((γ x i k).absolute t).addIndex j) := by
      have := entry_run R x 1
      rw [show ((1 : Fin 2) : ℕ) = 1 from rfl] at this
      rw [this]; exact hj
    show _ ↔ (tcv (entry (R.Z x) 0).2.1, tcv (entry (R.Z x) 1).2.1, (entry (R.Z x) 1).2.2.2 k) ∈ Hits ρ (d.z i - c)
    rw [e0, e1]
    show _ ↔ ((γ x i k).absolute t).addIndex j ∈ Good ∧ sg d γ i k s₀ x ≤ t ∧
      ∃ v ∈ Icc (sg d γ i k s₀ x) t, ρ ≤ ‖(γ x i k).η (min t v) + (d.z i - c)‖
    have e2 : ((γ x i k).absolute t).addIndex j ∈ Good := good_addIndex (good_absolute hG t) j
    refine Iff.trans (and_congr_right fun _ => ?_) (and_iff_right e2).symm
    exact exists_congr fun v => and_congr_right fun hv => by rw [min_eq_right hv.2]
  have hE := rd_en (i := i) (k := k) (r := run1 h γ i k s₀) hs t
  have hS : Rd P R.Z {x | sg d γ i k s₀ x ≤ t} := by
    refine ⟨{M | tcv (entry M 0).2.1 ≤ t}, measurableSet_le (measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp
      (measurable_entry 0)))) measurable_const, ae_of_all _ fun x => ?_⟩
    have e0 : (entry (R.Z x) 0).2.1 = .cut (sg d γ i k s₀ x) := by
      have := entry_run R x 0
      rw [show ((0 : Fin 2) : ℕ) = 0 from rfl] at this
      rw [this]; rfl
    show _ ↔ tcv (entry (R.Z x) 0).2.1 ≤ t
    rw [e0]; rfl
  refine (((hHit.compl.inter hE.compl).compl).inter hS).congr ?_
  filter_upwards [ae_rays' hs] with x hx
  have hG : γ x i k ∈ Good := ((hx i).adm k).good
  show ¬ (¬ (sg d γ i k s₀ x ≤ t ∧ _) ∧ ¬ (En d γ i k x ≤ t)) ∧ sg d γ i k s₀ x ≤ t ↔ Bef (.cut (tT d γ i k s₀ ρ c x)) t
  have e3 := tx_le_iff (ρ := ρ) (w := d.z i - c) hG.2.1 (sg_le (d := d) (γ := γ) (i := i) (k := k) (s₀ := s₀) x) t
  simp only [Bef, reduceCtorEq, false_or, tcv, tT, e3]
  generalize (∃ v ∈ Icc (sg d γ i k s₀ x) t, ρ ≤ ‖(γ x i k).η v + (d.z i - c)‖) = A
  generalize (sg d γ i k s₀ x ≤ t) = B
  generalize (En d γ i k x ≤ t) = C
  tauto

theorem geo2 [NeZero n] (hs : d.samples P h γ) : Geo P (run2 h γ i k s₀ ρ c) := (kn2 hs).geo (geo1 hs)

/-- Whether the stops come before a time is read from the ray up to this time. -/
theorem rd_tT [NeZero n] (hs : d.samples P h γ) (t : ℝ) :
    Rd P (snocRun (run0 h γ) (fun _ => i) fun _ => .cut t).Z {x | tT d γ i k s₀ ρ c x ≤ t} := by
  refine ((kn1 hs).down (a := fun x => .cut (tT d γ i k s₀ ρ c x)) hs (geo0 hs).meas (ae_of_all _ fun x => by simp) (kn2 hs) t).congr ?_
  filter_upwards [ae_rays' hs] with x hx
  have hG : γ x i k ∈ Good := ((hx i).adm k).good
  show Bef (.cut (sg d γ i k s₀ x)) t ∧ Bef (.cut (tT d γ i k s₀ ρ c x)) t ↔ tT d γ i k s₀ ρ c x ≤ t
  simp only [Bef, reduceCtorEq, false_or, tcv]
  exact and_iff_right_of_imp fun h1 => (tx_mem hG.2.1 (sg_le x)).1.trans h1

theorem rd_sg [NeZero n] (hs : d.samples P h γ) (t : ℝ) :
    Rd P (snocRun (run0 h γ) (fun _ => i) fun _ => .cut t).Z {x | sg d γ i k s₀ x ≤ t} := by
  refine ((kn1 (i := i) (k := k) (s₀ := s₀) hs).time t).congr (ae_of_all _ fun x => ?_)
  show Bef (.cut (sg d γ i k s₀ x)) t ↔ _
  simp only [Bef, reduceCtorEq, false_or, tcv]
  rfl

end IGBlueprint.Lib.N30_4FinCur
