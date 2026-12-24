import IGBlueprint.Lib.N79_1DlmDet
import IGBlueprint.Lib.N79_1Angle

/-!
# Node 79.1, a contact with line 1: two rays of the plane field

`pairGood_down`: `PairGood` is local. `ae_pair_plane`: two rays of one plane field, with two angles, are along passages which are `PairGood`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N79_1Plane (seen seen_part)

/-- **The heights are local**, the other direction of `banked_up`. -/
theorem banked_down {k : ℝ} {V U : Window} (hV : V ≤ U) {h : Fld U} {a : Passage} {s : ℝ} (pa : IsPath a) (hs : s ∈ a.I)
    (hsV : a.pos s ∈ points V) (hb : Banked k h a s) : Banked k (restrictField V h) a s := by
  obtain ⟨d, hd, h1, h2, -⟩ := pa.arc s hs
  have hc : ContinuousAt a.pos s := h2.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hN : Icc (s - d) (s + d) ∩ a.pos ⁻¹' points V ∈ 𝓝 s :=
    inter_mem (Icc_mem_nhds (by linarith) (by linarith)) (hc.preimage_mem_nhds (V.isOpen.mem_nhds hsV))
  refine banked_carry (V := V) (W := U) (f := id) (β := fun _ => 0) (T := fun _ _ => 0) (c := 0) (v := a) (u := s) (t := id)
    (I := Icc (s - d) (s + d) ∩ a.pos ⁻¹' points V) hV differentiableOn_id (injOn_id _) (fun z hz => hz) continuousOn_const
    ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩ (fun _ _ => tendsto_const_nhds) ?_ ⟨fun r hr => h1 hr.1, fun r hr => h1 hr.1,
      strictMonoOn_id, continuousOn_id, fun r hr => ⟨hr.2, rfl⟩, fun r _ w _ _ => ?_⟩ hN rfl hb
  · show ArgOf 0 ((w - z) / (w - z))
    rw [div_self (sub_ne_zero.2 (Ne.symm hzw))]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · rw [N25_2Pin.shift_zero, coord_id le_rfl, restrict_self]
  · simp

theorem pairGood_down {k : ℝ} {T : GraphTest} {V U : Window} (hV : V ≤ U) {h : Fld U} {a b : Passage}
    (hP : PairGood k T h a b) : PairGood k T (restrictField V h) a b := by
  obtain ⟨pa, pb, hP⟩ := hP
  refine ⟨pa, pb, fun s hs t ht hst hsV hn => ?_⟩
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ := hP s hs t ht hst (hV hsV) hn
  have hCV : C.pos t' ∈ points V := by rw [tC.pos, ← hst]; exact hsV
  have hO' : O ⊓ V ≤ O := inf_le_left
  refine ⟨A, C, s', t', O ⊓ V, inf_le_right, ⟨haO, hsV⟩, tA, tC, hfr, hrl,
    banked_down hV tA.pb tA.hb (by rw [tA.pos]; exact hsV) bA, ?_, ?_⟩
  · obtain ⟨d, hd, h1, h2, -⟩ := tC.pb.arc t' tC.hb
    have hN : Icc (t' - d) (t' + d) ∈ 𝓝 t' := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [bC, hN, (h2.continuousAt hN).preimage_mem_nhds (V.isOpen.mem_nhds hCV)] with r r1 r2 r3
    exact banked_down hV tC.pb (h1 r2) r3 r1
  · intro e D h1 h2 W hW hc N hN
    obtain ⟨R, r1, r2, r3, r4⟩ := hat e D h1 h2 W (hW.trans hO') hc N hN
    refine ⟨R, r1, r2, r3, ?_⟩
    rw [restrict_restrict hW inf_le_right, restrict_restrict (hW.trans inf_le_right) hV]
    rwa [restrict_restrict (hW.trans hO') hO] at r4

/-- Every piece of the curve `c` which is given by two times runs along the passage `a`. -/
def Along (c : Curve) (a : Passage) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioc 0 1) ∧ StrictMonoOn τ (Ioc 0 1) ∧
    ∀ r ∈ Ioc (0 : ℝ) 1, τ r ∈ a.I ∧ (c.part u v).run r = pt (a.pos (τ r))

/-- **Two rays of one plane field.** -/
theorem ae_pair_plane {k : ℝ} (hk : flowing k) {T : GraphTest} (hT : usualGraph k T) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (θ θ' : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∃ a b : Passage, PairGood k T h a b ∧ a.offset = -(θ * chi k) ∧ b.offset = -(θ' * chi k) ∧
      ∀ T₁ T₂ : ℝ, Along (seen (ray F θ z h) z T₁) a ∧ Along (seen (ray F θ' w h) w T₂) b := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨S₂, -, hS₂, hS₂'⟩ := exists_ray_sample hk hF θ' w
  have hf : SameField (.plane (sd k).r) k (plaw (sd k)) (fun i : Bool => if i then w else z) (fun i => if i then θ' else θ)
      (id : PlaneField → PlaneField) (fun G i => if i then S₂ G else S G) := by
    refine ⟨hk, fits_plane hk, hprob, hid, fun i => ?_⟩
    cases i
    · simpa using hS
    · simpa using hS₂
  filter_upwards [pairStepE hk (.plane (sd k).r) (plaw (sd k)) _ _ _ _ hf T hT, ae_ray hk hF θ z, ae_ray hk hF θ' w, hS', hS₂']
    with h h1 n1 n2 h2 h3
  obtain ⟨j, hj⟩ := h2
  obtain ⟨j', hj'⟩ := h3
  have h4 := h1 false true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h4
  have key : ∀ (e : PlaneRay) (x : ℂ) (n : ℤ) (φ : ℝ), Nice e → ∀ T₁ : ℝ,
      Along (seen e x T₁) (Passage.ray (⊤ : Window) x (e.addIndex n).sequence k φ) := by
    intro e x n φ he T₁ u v hu huv hv
    obtain ⟨τ, t1, t2, t3⟩ := seen_part (e := e) (z := x) (he.ridge x) T₁ hu huv hv
    refine ⟨τ, t1, t2, fun r hr => ⟨?_, ?_⟩⟩
    · show τ r ∈ (Passage.fromRay ⊤ x (e.addIndex n).sequence (.flow k 0 0) φ 0).I
      rw [he.dom]; trivial
    · rw [(t3 r hr).1]
      exact congrArg pt (he.pos_eq (z := x) (p := .flow k 0 0) (θ := φ) (i := 0) (j := n) (τ r)).symm
  have off : ∀ (x : ℂ) (γ : Ray) (φ : ℝ), (Passage.ray (⊤ : Window) x γ k φ).offset = -(φ * chi k) := by
    intro x γ φ
    show -φ * chi k - ((0 : ℤ) : ℝ) * _ = _
    push_cast; ring
  refine ⟨_, _, ⟨h4.1, h4.2.1, fun s hs t ht hst _ hn => h4.2.2 s hs t ht hst hn⟩, off _ _ _, off _ _ _, fun T₁ T₂ => ⟨?_, ?_⟩⟩
  · rw [hj]; exact key _ z j θ n1 T₁
  · rw [hj']; exact key _ w j' θ' n2 T₂

end IGBlueprint.Lib.N79_1Dlm
