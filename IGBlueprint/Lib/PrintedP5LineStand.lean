import IGBlueprint.Lib.PrintedP5Count
import IGBlueprint.Lib.PrintedP5Samples
import IGBlueprint.Lib.PrintedP5HeightDefs
import IGBlueprint.Lib.PrintedP5Record
import IGBlueprint.Lib.N25_5BankProbe
import IGBlueprint.Lib.N26_2Hvalue

/-!
# IG IV, Theorem 1.7: the mean of a stopped line and the means of the rays

* `ae_line_clear`: almost every field has a clear line, for every version of the line;
* `exists_value`: the value of a harmonic mean at a point is a measurable function of the field;
* `ae_stand`: at a positive stopping time which is reached, the mean of the stopped line has at common banks the values of
  the stopped ordinary rays;
* `exists_height_integer`: one measurable integer with the jumps of the line, for one stopping time and any record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N46_2Fin (Arcy arcy_of_cont)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {b : Background} {u : ℂ} {v : ℝ}

/-- A continued line is clear. -/
theorem clearLine_of_cont {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {U : Window} {h : Fld U} {a : OffRay}
    (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ (Complex.exp u) h) (hc : a.continuation p u v h) :
    ClearLine hk hG F φ (Complex.exp u) h a := by
  have hU : ∀ t, Complex.exp (a.u t) ∈ points U := fun t => (hc.1.2.2.1 (mem_range_self t)).1
  refine ⟨arcy_of_cont hc, hU, fun t ht => ?_⟩
  have H := fl_of_cont hv hh hc ht
  obtain ⟨d, hd, -, hi⟩ := H.locArc
  obtain ⟨i, q, ρ, n, o, g, c, s, r, B, H', hN, -⟩ := short_ray hh hc.1.1 (hU t) H one_pos
    (Icc_mem_nhds (show t - d < t by linarith) (show t < t + d by linarith))
  exact ⟨⟨i, q, ρ, n, o⟩, g, c, H'.seen hc.1.1 (hi.mono hN)⟩

/-- **Almost every field has a clear line**, for every version of the line. -/
theorem ae_line_clear (hb : Bgd b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (hv : φ * (sd p.q).σ = v) {a : Fld b.U → OffRay} (ha : OffGraph b p u v a) :
    ∀ᵐ h ∂b.law, ClearLine hk hG F φ (Complex.exp u) h (a h) := by
  filter_upwards [ha.2, hb.lift hp hk (ae_gst hk hG hF φ (Complex.exp u))] with h h1 h2
  exact clearLine_of_cont hv (fun L hL => (h2 L hL).imp fun g hg => ⟨hg.1.1, hg.2⟩) h1.1

/-- **The value of a mean at a point is a measurable function**, off the set outside which the mean is harmonic. -/
theorem exists_value {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {M : Ω → Fld U} (hM : AEMeasurable M P)
    {S : Ω → Set ℂ} (h : ∀ᵐ x ∂P, IsClosed (S x) ∧ HarmonicDist (M x) (points U \ S x)) (z : ℂ) :
    ∃ W : Ω → ℝ, Measurable W ∧ ∀ᵐ x ∂P, z ∈ points U → z ∉ S x → hvalue (M x) z = W x := by
  by_cases hz : z ∈ points U
  swap
  · exact ⟨fun _ => 0, measurable_const, ae_of_all _ fun _ h => absurd h hz⟩
  obtain ⟨e, he, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hz)
  have hδ : ∀ n : ℕ, 0 < e / ((n : ℝ) + 1) := fun n => by positivity
  have hδe : ∀ n : ℕ, e / ((n : ℝ) + 1) ≤ e := fun n =>
    div_le_self he.le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hB : ∀ n : ℕ, Metric.closedBall z (e / ((n : ℝ) + 1)) ⊆ points U := fun n =>
    (Metric.closedBall_subset_closedBall (hδe n)).trans hball
  let ψ : ℕ → Test U := fun n => N25_5BankProbe.meanTest z (hδ n) (hB n)
  refine ⟨fun x => limsup (fun n => hM.mk M x (ψ n)) atTop,
    Measurable.limsup fun n => (LQGMetric.measurable_distOn_apply (ψ n)).comp hM.measurable_mk, ?_⟩
  filter_upwards [h, hM.ae_eq_mk] with x hx hxM _ hzS
  obtain ⟨hS, g, hg, hr⟩ := hx
  let A : Window := ⟨points U \ S x, U.isOpen.sdiff hS⟩
  have hA : points A = points U \ S x := rfl
  have hzA : z ∈ points U \ S x := ⟨hz, hzS⟩
  rw [← hxM, N26_2.hvalue_eq (U.isOpen.sdiff hS) sdiff_subset hg hr hzA]
  obtain ⟨d, hd, hdA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((U.isOpen.sdiff hS).mem_nhds hzA)
  have hlim : Tendsto (fun n : ℕ => e / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul e
    rw [mul_zero] at h1
    exact h1.congr fun n => by ring
  have hev : (fun n => M x (ψ n)) =ᶠ[atTop] fun _ => g z := by
    filter_upwards [hlim.eventually (gt_mem_nhds hd)] with n hn
    have hsub : Metric.closedBall z (e / ((n : ℝ) + 1)) ⊆ points A :=
      (Metric.closedBall_subset_closedBall hn.le).trans hdA
    rw [hr _ ((N25_5BankProbe.tsupport_meanTest z (hδ n) (hB n)).trans hsub)]
    exact N25_5BankProbe.integral_meanTest (V := A) hg z (hδ n) hsub
  exact ((tendsto_const_nhds.congr' hev.symm).limsup_eq).symm

section Line

variable {a : Fld b.U → OffRay} {T : Fld b.U → ℝ} {M : Fld b.U → Fld b.U}

/-- The facts on a line stopped at a stopping time. -/
theorem line_facts (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (h0 : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (ha : OffGraph b p u v a) (hT : LineStop b a T) :
    AEMeasurable (fun h => offStopped (a h) (T h)) b.law ∧
    (∀ᵐ h ∂b.law, IsCompact (offSet (offStopped (a h) (T h))) ∧ IsConnected (offSet (offStopped (a h) (T h))) ∧
      offSet (offStopped (a h) (T h)) ⊆ points b.U ∧
      b.allowed (win (points b.U \ offSet (offStopped (a h) (T h))))) ∧
    Containment b b.law id fun h => win (points b.U \ offSet (offStopped (a h) (T h))) := by
  obtain ⟨h1, h2, h3, -⟩ := offStopped_local_germ hb hp hk.2 h0 hu ha hT.1 hT.2
  refine ⟨h1, ?_, h3⟩
  filter_upwards [h2, ha.2] with h h4 h5
  refine ⟨h4.1, ⟨h4.2.1, ?_⟩, h4.2.2⟩
  rw [offSet_stopped h5.1.1.1]
  exact isPreconnected_Icc.image _ (Complex.continuous_exp.comp h5.1.1.1).continuousOn

/-- **The mean of the stopped line has at common banks the values of the rays.** -/
theorem ae_stand (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (hv : φ * (sd p.q).σ = v) (h0 : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U)
    (ha : OffGraph b p u v a) (hT : LineStop b a T) (hM : LineMean b a T M)
    {C : Lbl → Fld b.U → Curve} {Mr : Lbl → Fld b.U → Fld b.U}
    (hr : ∀ α : Lbl, α.good (Complex.exp u) b.U → RayRecord b p hk hG F φ (Complex.exp u) α (C α) (Mr α))
    (hs : ∀ᵐ h ∂b.law, Sample hk hG F φ (Complex.exp u) h (fun α => (C α h).finiteTrace) fun α => hvalue (Mr α h)) :
    ∀ᵐ h ∂b.law, Stand hk hG F φ (Complex.exp u) h (a h) (T h) (fun α => (C α h).finiteTrace)
      (fun α => hvalue (Mr α h)) (hvalue (M h)) := by
  obtain ⟨-, h2, h3⟩ := line_facts hb hp hk h0 hu ha hT
  have wl : ∀ᵐ h ∂b.law, b.allowed (win (points b.U \ offSet (offStopped (a h) (T h)))) ∧
      IsCompact (b.wall (win (points b.U \ offSet (offStopped (a h) (T h))))) ∧
      IsConnected (b.wall (win (points b.U \ offSet (offStopped (a h) (T h))))) := h2.mono fun h hh => by
    rw [N25_1.wall_win_sdiff hh.1.isClosed hh.2.2.1]
    exact ⟨hh.2.2.2, hh.1, hh.2.1⟩
  have wr : ∀ α : Lbl, α.good (Complex.exp u) b.U → ∀ᵐ h ∂b.law,
      b.allowed (win (points b.U \ (C α h).finiteTrace)) ∧
      IsCompact (b.wall (win (points b.U \ (C α h).finiteTrace))) ∧
      IsConnected (b.wall (win (points b.U \ (C α h).finiteTrace))) := fun α hα =>
    (hr α hα).facts.mono fun h hh => by
      rw [N25_1.wall_win_sdiff hh.1.isClosed hh.2.2.1]
      exact ⟨hh.2.2.2, hh.1, hh.2.1⟩
  have a1 : ∀ᵐ h ∂b.law, ∀ α : Lbl, α.good (Complex.exp u) b.U →
      IsCompact (C α h).finiteTrace ∧ (C α h).finiteTrace ⊆ points b.U :=
    ae_all_iff.2 fun α => eventually_imp_distrib_left.2 fun hα =>
      (hr α hα).facts.mono fun h hh => ⟨hh.1, hh.2.2.1⟩
  have a2 := ae_all_iff.2 fun α : Lbl => eventually_imp_distrib_left.2 fun hα : α.good (Complex.exp u) b.U =>
    common_bank hb hp hk hM (hr α hα).record wl (wr α hα) h3 (hr α hα).contain
  filter_upwards [ae_line_clear (hb.imp_left And.left) hp hk hG hF hv ha, hs, hT.2, h2, a1, a2] with h b1 b2 b3 b4 b5 b6
  refine ⟨b2, b1, b3.1, b3.2, fun α hα f R hf h1 h2 => ?_⟩
  refine b6 α hα f R hf (fun y hy => ?_) fun z hz => ?_
  · rw [N25_1.wall_win_sdiff b4.1.isClosed b4.2.2.1, N25_1.wall_win_sdiff (b5 α hα).1.isClosed (b5 α hα).2]
    exact h1 y hy
  · rw [points_off b4.1, points_off (b5 α hα).1]
    exact h2 hz

/-- The values of the mean off the stopped line are measurable. -/
theorem line_value (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (h0 : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (ha : OffGraph b p u v a) (hT : LineStop b a T) (hM : LineMean b a T M) (z : ℂ) :
    ∃ W : Fld b.U → ℝ, Measurable W ∧ ∀ᵐ h ∂b.law, z ∈ points b.U → z ∉ offSet (offStopped (a h) (T h)) →
      hvalue (M h) z = W h := by
  obtain ⟨-, h2, -⟩ := line_facts hb hp hk h0 hu ha hT
  refine exists_value hM.mean.2.1 ?_ z
  filter_upwards [h2, hM.mean.2.2.2.1] with h h3 h4
  rw [points_off h3.1] at h4
  exact ⟨h3.1.isClosed, h4⟩

/-- **One measurable integer with the jumps of the line**, for one stopping time and any record `R`. -/
theorem exists_height_integer {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] (hb : offCoreFits b p) (hp : p.good)
    (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (hv : φ * (sd p.q).σ = v)
    (h0 : 0 ∈ points b.U) (hu : Complex.exp u ∈ points b.U) (hS : CommonArc p.q)
    (ha : OffGraph b p u v a) (hT : LineStop b a T) (hM : LineMean b a T M)
    {C : Lbl → Fld b.U → Curve} {Mr : Lbl → Fld b.U → Fld b.U}
    (hr : ∀ α : Lbl, α.good (Complex.exp u) b.U → RayRecord b p hk hG F φ (Complex.exp u) α (C α) (Mr α))
    (hs : ∀ᵐ h ∂b.law, Sample hk hG F φ (Complex.exp u) h (fun α => (C α h).finiteTrace) fun α => hvalue (Mr α h))
    {Q : Fld b.U → ℝ} (hQ : AEMeasurable Q b.law) {R : Fld b.U → Y} (hR : AEMeasurable R b.law) {E : Set Y}
    (hRQ : ∀ h h', R h = R h' → R h ∈ E → Q h = Q h' ∧ offStopped (a h) (Q h) = offStopped (a h') (Q h))
    (hRE : ∀ h, R h ∈ E → 0 < Q h ∧ ∃ t : ℝ, 0 ≤ t ∧ (a h).size t = Q h) :
    ∃ N : Fld b.U → ℤ, Measurable N ∧ ∃ Ω : Set (Fld b.U), (∀ᵐ h ∂b.law, h ∈ Ω) ∧
      (∀ h ∈ Ω, Stand hk hG F φ (Complex.exp u) h (a h) (T h) (fun α => (C α h).finiteTrace)
        (fun α => hvalue (Mr α h)) (hvalue (M h))) ∧
      ∀ h ∈ Ω, ∀ h' ∈ Ω, R h = R h' → R h ∈ E →
        Jumps hk hG F φ (Complex.exp u) h h' (a h) (a h') (fun α => (C α h).finiteTrace) (fun α => hvalue (Mr α h))
          (fun α => hvalue (Mr α h')) (Q h) (N h - N h') :=
  exists_line_integer (K := fun α h => (C α h).finiteTrace) (V := fun α h => hvalue (Mr α h))
    (V₀ := fun h => hvalue (M h)) (hb.imp_left And.left) hp hS ha.1 hT.1.1 hQ
    (ae_stand hb hp hk hG hF hv h0 hu ha hT hM hr hs) (line_facts hb hp hk h0 hu ha hT).1
    (fun z => line_value hb hp hk h0 hu ha hT hM (ratC z)) hR hRQ hRE

end Line

end IGBlueprint.PrintedP5
