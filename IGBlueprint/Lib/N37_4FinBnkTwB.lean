import IGBlueprint.Lib.N37_4FinBnkTwA
import IGBlueprint.Lib.N43_1FinRay

/-!
# Node 37.4, `TwinRead`: tools for the assembly

`Cix.same`: the chart depends only on the past. `exists_exit`: the first exit of the first ray from a window. `cap_set`: a closed cap of a
view is a compact connected set in the plane which touches the past.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Prop (Twin)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Psi_period)
open IGBlueprint.Lib.N28_4Fin (Pr cw)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin (hat)
open QuantumZipper (H)

variable {U : Window} {a q : Ray} {e e' : PlaneRay} {T : ℝ}

/-- Two logarithms of one curve differ by a multiple of the period. -/
theorem log_turn {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ t ≤ T, Complex.exp (f t) = Complex.exp (g t)) :
    ∃ n : ℤ, ∀ t ≤ T, f t = deck n (g t) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h T le_rfl)
  refine ⟨n, fun t ht => ?_⟩
  have h1 := N23_1Fin.const_of_exp_eq_one (h := fun s => f s - g s) ht (hf.sub hg).continuousOn fun s hs => by
    rw [Complex.exp_sub, h s hs.2, div_self (Complex.exp_ne_zero _)]
  have h2 : f t - g t = f T - g T := h1
  have h3 : f t = g t + (f T - g T) := by rw [← h2]; ring
  rw [h3, hn]; unfold deck fullTurn; push_cast; ring

theorem epsi_period (e : PlaneRay) (s : ℝ) (y : ℂ) (k : ℤ) : epsi e s (y + 2 * π * k) = epsi e s y := by
  unfold epsi
  rw [Psi_period, show Psi e s y - 2 * π * k * Complex.I = Psi e s y - k * (2 * π * Complex.I) by ring, Complex.exp_sub,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- The places of the force points of two rays with the same past. -/
theorem frc_same (h : Fine e) (h' : Fine e') (hη : ∀ t ≤ T, e.η t = e'.η t) (hf : ∀ u < T, e.η u ≠ e.η T) :
    e.trace T = e'.trace T ∧ e.inv T = e'.inv T ∧ e.X T = e'.X T ∧ ∃ n : ℤ, frc e T = frc e' T + 2 * π * n := by
  obtain ⟨n, hn⟩ := log_turn h.cont h'.cont fun t ht => by rw [h.exp, h'.exp, hη t ht]
  have h1 : ∀ t ≤ T, e.tipLog t = (e'.addIndex n).tipLog t := fun t ht => by rw [hn t ht, tipLog_turn]; rfl
  obtain ⟨a1, a2, a3⟩ := same_tip h (h'.addIndex n) h1
  have a4 := same_X h (h'.addIndex n) h1 hf
  refine ⟨a1, a2, a4, -n, ?_⟩
  have b1 : e.U T = e'.U T + n * fullTurn := a3
  have b2 : e.X T = e'.X T := a4
  unfold frc
  rw [b1, b2]; unfold fullTurn; push_cast; ring

namespace Cix
variable {i : Cix}

/-- **The chart of an index depends only on the past.** -/
theorem same (h : Fine e) (h' : Fine e') (hη : ∀ t ≤ (i.t : ℝ), e.η t = e'.η t) (hf : ∀ u < (i.t : ℝ), e.η u ≠ e.η i.t) :
    i.phi e = i.phi e' ∧ i.view e = i.view e' ∧ i.cap e = i.cap e' ∧ i.core e = i.core e' := by
  obtain ⟨-, h2, -, n, h3⟩ := frc_same h h' hη hf
  have hP : ∀ z, i.plc e z = i.plc e' z + 2 * π * n := fun z => by unfold plc; rw [h3]; push_cast; ring
  have h4 : i.phi e = i.phi e' := funext fun z => by
    show epsi e i.t (i.plc e z) = epsi e' i.t (i.plc e' z)
    rw [hP, epsi_period]
    unfold epsi Psi; rw [h2]
  refine ⟨h4, ?_, by unfold cap; rw [h4], by unfold core cap; rw [h4]⟩
  unfold view
  rw [h4]
  congr 1
  funext x
  rw [hP, h2, N29_7Fin.exp_period]

end Cix

/-- **The first exit from a window.** -/
theorem exists_exit (r : Rays U a) {V : Window} (hVU : insideCompactly V U) (h0 : (0 : ℂ) ∈ points V) :
    ∃ T ∈ Alive U a, (∀ u < T, posAt U a u ∈ points V) ∧ posAt U a T ∉ points V := by
  obtain ⟨T₁, hT₁, h1⟩ := r.esc _ hVU.2 hVU.1
  obtain ⟨T₂, hT₂, h2⟩ := r.later hT₁
  have h3 : posAt U a T₂ ∉ points V := fun h => h1 T₂ hT₂ h2 (subset_closure h)
  set S : Set ℝ := {t | t ≤ T₂ ∧ posAt U a t ∉ points V} with hS
  have hc : ∀ t ≤ T₂, ContinuousAt (posAt U a) t := fun t ht => r.fine.walks.continuousAt_pos (N28_2Fin.low_alive hT₂ ht)
  obtain ⟨m, hm⟩ := eventually_atBot.1 ((pos_atBot r.fine).eventually (V.isOpen.mem_nhds h0))
  have hb : BddBelow S := ⟨m, fun t ht => le_of_not_ge fun h => ht.2 (hm t h)⟩
  have hne : S.Nonempty := ⟨T₂, le_rfl, h3⟩
  have hcl : IsClosed S := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have h4 : t ≤ T₂ := closure_minimal (fun s (hs : s ∈ S) => hs.1) isClosed_Iic ht
    refine ⟨h4, fun h5 => ?_⟩
    obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.1 ht _ ((hc t h4) (V.isOpen.mem_nhds h5))
    exact hs'.2 hs
  have hT := hcl.csInf_mem hne hb
  refine ⟨sInf S, N28_2Fin.low_alive hT₂ hT.1, fun u hu => ?_, hT.2⟩
  by_contra h
  exact absurd (csInf_le hb ⟨hu.le.trans hT.1, h⟩) (not_le.2 hu)

/-- The past of a ray is compact and connected. -/
theorem past_cc (h : N28_2Fin.Fine U q) (hT : T ∈ Alive U q) :
    IsCompact (insert 0 (posAt U q '' Iic T)) ∧ IsConnected (insert 0 (posAt U q '' Iic T)) :=
  N43_1Fin.Trk.past ⟨fun _ ht => (h.walks.continuousAt_pos (N28_2Fin.low_alive hT ht)).continuousWithinAt, pos_atBot h⟩

namespace Cix
variable {i : Cix}

theorem Ok.valid (h : i.Ok) : i.N.valid := kn_valid h.hh h.h₁ h.h₂ h.h₃
theorem Ok.p₃ (h : i.Ok) : 0 < (i.a₃ : ℝ) := (h.h₁.trans h.h₂).trans h.h₃
theorem Ok.chart (h : i.Ok) : N27_1Fin.CapChart i.m 1 i.k := chFam_spec.2.1 _ h.mem
theorem Ok.outer (h : i.Ok) : points i.N.outer.inside = N27_1Fin.kcap i.h i.a₃ :=
  N27_1Fin.points_win (N27_1Fin.kcap_region h.hh h.p₃).op
theorem Ok.outer_cpt (h : i.Ok) : IsCompact (closure (points i.N.outer.inside)) := by
  rw [h.outer]; exact (N27_1Fin.kcap_region h.hh h.p₃).cpt
theorem Ok.outer_up (h : i.Ok) : points i.N.outer.inside ⊆ H := by rw [h.outer]; exact (N27_1Fin.kcap_region h.hh h.p₃).up
theorem Ok.outer_hi (h : i.Ok) : closure (points i.N.outer.inside) ⊆ Hi := by rw [h.outer]; exact cap_hi h.hh h.p₃ h.h₄

theorem Ok.hat_mem (h : i.Ok) {z : ℂ} (hz : z ∈ H) : hat i.m i.k z ∈ H := by rw [N27_1Fin.hat_up hz]; exact h.chart.maps hz

theorem Ok.plc_mem (h : i.Ok) (e : PlaneRay) {z : ℂ} (hz : z ∈ H) : i.plc e z ∈ H := by
  have h1 : 0 < (hat i.m i.k z).im := h.hat_mem hz
  show 0 < ((frc e i.t : ℂ) + hat i.m i.k z).im
  rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact h1

/-- The view in the half-plane is the chart. -/
theorem Ok.view_val (h : i.Ok) (hg : e.generated) {z : ℂ} (hz : z ∈ H) : (i.view e).f (pt z) = pt (i.phi e z) :=
  N29_7Fin.inv_exp hg (N29_7Fin.vis_of_pos hg _ (h.plc_mem e hz))

theorem Ok.phi_diff (h : i.Ok) (hg : e.generated) : DifferentiableOn ℂ (i.phi e) H :=
  (epsi_diff hg _).comp ((h.chart.diff.congr fun z hz => N27_1Fin.hat_up hz).const_add _) fun _ hz => h.plc_mem e hz

theorem Ok.phi_ext (h : i.Ok) (hg : e.generated) {z : ℂ} (hz : z ∈ H) : i.phi e z ∈ e.exterior i.t := epsi_ext hg _ (h.plc_mem e hz)

end Cix

/-- **A closed cap of a view in the plane.** -/
theorem cap_set {C : Window} {c : SlitView} (hc : c.valid C) {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (hI : (kc h b).flat ⊆ c.I) {K : Set ℂ}
    (hK : ∀ x ∈ (kc h b).flat, ∃ w ∈ K, c.f (realPt x) = pt w) : ∃ S : Set ℂ, IsCompact S ∧ IsConnected S ∧
      pt '' S = c.f '' closure (onSphere (kc h b).inside) ∧ (∃ w ∈ K, w ∈ S) ∧ S ⊆ points C ∪ K := by
  have hR := N27_1Fin.kcap_region hh hb
  have hv := N27_1Fin.capW_valid hR
  have hin : onSphere (kc h b).inside = pt '' N27_1Fin.kcap h b := hR.onS
  have hcl : closure (onSphere (kc h b).inside) = pt '' closure (N27_1Fin.kcap h b) := by rw [hin, hR.closure_pt]
  have hsub : closure (onSphere (kc h b).inside) ⊆ half ∪ realPt '' (kc h b).flat := by
    rw [hcl]
    rintro _ ⟨z, hz, rfl⟩
    have h0 : 0 ≤ z.im := by rw [N27_1Fin.closure_kcap hh hb] at hz; exact hz.1
    rcases h0.eq_or_lt with h1 | h1
    · have h2 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1.symm)
      refine Or.inr ⟨z.re, N4_1.cap_real_mem_flat_of_closure hv ?_, by show pt _ = pt z; rw [← h2]⟩
      show (z.re : ℂ) ∈ closure (points (win _))
      rw [N27_1Fin.points_win hR.op, ← h2]; exact hz
    · exact Or.inl ⟨z, h1, rfl⟩
  have hcc : ContinuousOn c.f (closure (onSphere (kc h b).inside)) :=
    hc.2.2.2.2.2.1.mono (hsub.trans (union_subset_union_right _ (image_mono hI)))
  have hfin : c.f '' closure (onSphere (kc h b).inside) ⊆ pt '' (points C ∪ K) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hsub hx with h1 | ⟨x, h1, rfl⟩
    · obtain ⟨w, hw, h2⟩ := hc.2.2.2.2.1.2.2.1.mapsTo h1
      exact ⟨w, Or.inl (hc.1 hw), h2⟩
    · obtain ⟨w, hw, h2⟩ := hK x h1
      exact ⟨w, Or.inr hw, h2.symm⟩
  have hcp : IsCompact (c.f '' closure (onSphere (kc h b).inside)) := by
    refine IsCompact.image_of_continuousOn ?_ hcc
    rw [hcl]; exact hR.cpt.image OnePoint.continuous_coe
  have hcn : IsConnected (c.f '' closure (onSphere (kc h b).inside)) := by
    refine IsConnected.image ?_ _ hcc
    rw [hin]; exact (hR.conn.image _ OnePoint.continuous_coe.continuousOn).closure
  have hi := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing
  have hr : c.f '' closure (onSphere (kc h b).inside) ⊆ range pt := hfin.trans (image_subset_range _ _)
  have e : pt '' (pt ⁻¹' (c.f '' closure (onSphere (kc h b).inside))) = c.f '' closure (onSphere (kc h b).inside) := image_preimage_eq_of_subset hr
  refine ⟨pt ⁻¹' (c.f '' closure (onSphere (kc h b).inside)), (hi.isCompact_preimage_iff hr).2 hcp, ?_, e, ?_, fun z hz => ?_⟩
  · refine ⟨?_, hi.isPreconnected_image.1 (Eq.mpr (congrArg IsPreconnected e) hcn.2)⟩
    obtain ⟨x, hx⟩ := hcn.1
    obtain ⟨w, rfl⟩ := hr hx
    exact ⟨w, hx⟩
  · have h0 : (0 : ℝ) ∈ (kc h b).flat := ⟨neg_nonpos.2 hb.le, hb.le⟩
    obtain ⟨w, hw, h1⟩ := hK 0 h0
    exact ⟨w, hw, _, N4_1.realPt_mem_closure hv h0, h1⟩
  · obtain ⟨w, hw, h1⟩ := hfin hz
    rwa [← OnePoint.coe_injective h1]

namespace Serves
variable {d : SlitFace} {v : SlitView} {N : Nest} {w₁ w₂ s₀ t₀ : ℝ} {i : Cix} (h : Serves (U := U) (a := a) d v N w₁ w₂ i e s₀ t₀)
include h

theorem gen : e.generated := h.stg.m.ln.fine.gen

/-- The first ray is not in the region of the chart. -/
theorem off (r : Rays U a) {p : Seed} (hd : d.valid p U a) {u : ℝ} (hu : u ∈ Alive U a) : posAt U a u ∉ i.cap e := by
  rintro ⟨z, hz, hz'⟩
  have h1 : i.phi e z ∈ points (win (i.phi e '' H)) := by
    have h2 : pt (i.phi e z) ∈ onSphere (i.view e).W := by
      rw [← h.ok.view_val h.gen hz]
      exact h.valid.2.2.2.2.1.2.2.1.mapsTo (mem_image_of_mem _ hz)
    obtain ⟨w, hw, hw'⟩ := h2
    rwa [← OnePoint.coe_injective hw']
  obtain ⟨z₀, -, h3⟩ := hd.1
  have h2 : i.phi e z ∈ points d.C := h.valid.1 h1
  rw [h3] at h2
  exact (connectedComponentIn_subset _ _ h2).2 (by rw [hz']; exact N27_6Fin.posAt_range r.fine hu)

/-- **The index fits to each ray with the same past which stays off the region of the chart.** -/
theorem fits (hf : Fine e') (hη : ∀ t ≤ (i.t : ℝ), e'.η t = e.η t) (ht : ∀ u ≥ (i.t : ℝ), e'.η u ∉ i.cap e) : i.Fits e' := by
  have h1 : ∀ u < (i.t : ℝ), e'.η u ≠ e'.η i.t := fun u hu => by rw [hη u hu.le, hη _ le_rfl]; exact h.stg.fresh u hu
  obtain ⟨-, -, h2, -⟩ := Cix.same hf h.stg.m.ln.fine hη h1
  obtain ⟨-, -, h3, -⟩ := frc_same hf h.stg.m.ln.fine hη h1
  exact ⟨h1, by rw [h3]; exact h.pos, by rw [h2]; exact ht⟩

end Serves

end IGBlueprint.Lib.N37_4Fin
