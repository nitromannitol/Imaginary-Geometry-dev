import MoT.S16C3AE
import MoT.S16C3AF
import MoT.S16C3AB

/-!
# Piece 16.C3a, part G: the length of a piece of the other cut is a part of the length of one bead

`bank_base`: the outer bank of a piece is the real base of its pocket; so two pieces which share a point of the outer bank are one (`shared`), and every real
point off the chord is in an outer bank (`ray_cover`). `Cfg.read`: the length on `A` of a piece of the other cut is the length of one bead, over an interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open IGBlueprint.Lib.N5_3Fin (Good shore contacts contact_order gap_left height_base left_contacts dom_of_overlap)
open IGBlueprint.Lib.N3_2 (heightOf)

namespace MoT.S16C3A

variable {γ : ℝ} {h : PlaneField} {A B : Curve} {d d' : CutData} {c c' : ℕ → Curve} {s : Side}

section Bank

variable {W : Curve} {w w' : Piece}

theorem bank_run (hw : PieceOn W s w) {y : ℝ} (hy : 0 < y) :
    w.F (realPt (s.sign * y)) = (rayCurve s).run (w.u s y) ∧ w.u s y ∈ Ioo (w.a s) (w.b s) ∧ w.u s y ∈ Ioo (0 : ℝ) 1 := by
  have h := (hw.2 s).2
  rw [show walls (sideOf s) (fun _ : Fin 1 => W) s = rayCurve s from S12E1.wall_out s W] at h
  obtain ⟨l0, -, l2, -, -, ui, uf⟩ := h
  have h1 : w.u s y ∈ Ioo (w.a s) (w.b s) := ui ▸ mem_image_of_mem _ (show y ∈ Ioi (0 : ℝ) from hy)
  exact ⟨uf y hy, h1, l0.trans_lt h1.1, h1.2.trans_le l2⟩

theorem mem_ray (s : Side) {y : ℝ} (hy : 0 < y) : s.sign * y ∈ s.ray := by
  show 0 < s.sign * (s.sign * y); rw [← mul_assoc, S16C3B.sign_sq, one_mul]; exact hy

theorem of_physical {z : Sph} (hz : z ∈ s.physicalRay) : ∃ r > 0, z = realPt (s.sign * r) := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨s.sign * x, hx, by rw [← mul_assoc, S16C3B.sign_sq, one_mul]⟩

theorem mem_bank {F : SphereMap} {z : Sph} : z ∈ bank F s ↔ ∃ y > 0, F (realPt (s.sign * y)) = z := by
  constructor
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := of_physical hx
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨_, mem_ray s hy, rfl⟩, rfl⟩

theorem piece_half (hw : PieceOn W s w) : w.U ⊆ half := by
  obtain ⟨z, -, e⟩ := hw.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- **The outer bank of a piece is the real base of its pocket.** -/
theorem bank_base (hc : Good W) (hw : PieceOn W s w) : ∃ q : Pocket, q.ofChord W ∧ q.side = s ∧ onSphere q.dom = w.U ∧ bank w.F s = q.base := by
  have h0 := hw.1
  rw [S12E1.half_walls] at h0
  obtain ⟨q, hq, hU⟩ := S28C3.comp_pocket hc h0
  have hs : q.side = s := (S28C3.outer_pocket hq).1 (hU ▸ (S28C3.outer_iff_piece hc).2 ⟨w, hw, rfl⟩)
  refine ⟨q, hq, hs, hU, Subset.antisymm ?_ ?_⟩
  · -- the times of the bank are between the two contacts
    obtain ⟨v, v', hv0, -, hv1, e, e', hb⟩ := S28C3.base_ray hc hq
    rw [hs] at e e' hb
    have hsub : ∀ t ∈ Ioo (w.a s) (w.b s), t ∈ Icc v v' := by
      intro t ht
      obtain ⟨-, -, -, -, -, ui, -⟩ := (hw.2 s).2
      obtain ⟨y, hy, rfl⟩ : t ∈ w.u s '' Ioi 0 := ui ▸ ht
      obtain ⟨h1, -, h3⟩ := bank_run hw hy
      have h4 : (rayCurve s).run (w.u s y) ∈ closure (onSphere q.dom) := by
        rw [hU, ← h1]; exact S12E1.closure_chart (hw.2 s).1 (Lib.N9_8.realPt_mem_closure_half _)
      have hr : (rayCurve s).run (w.u s y) ∈ s.physicalRay := S12E1.ray_open s ▸ mem_image_of_mem _ h3
      have simp' := S13C0.ray_simple s
      rcases Lib.N6_6Region.closed_cases hq h4 with h | h | ⟨τ, hτ, h⟩
      · exact absurd (Lib.N6_6Region.dom_in hq h).1 (S12G.shore_not_half (s := s) (subset_closure hr))
      · rw [hb] at h
        obtain ⟨t', ht', e1⟩ := h
        obtain rfl := simp' ⟨hv0.trans ht'.1.le, ht'.2.le.trans hv1⟩ (Ioo_subset_Icc_self h3) e1
        exact Ioo_subset_Icc_self ht'
      · have hc' : τ ∈ contacts s W := ⟨⟨hq.1.trans hτ.1, hτ.2.trans hq.2.2.1⟩, by show _ ∈ shore s; rw [h]; exact subset_closure hr⟩
        have hvv : v < v' := by
          by_contra hn
          have hne := S12G.base_nonempty q
          rw [hb, Ioo_eq_empty hn, image_empty] at hne; exact not_nonempty_empty hne
        have h5 : τ = q.first ∨ τ = q.last := by
          by_contra! hn
          exact disjoint_left.1 (gap_left hc hq hs) ⟨lt_of_le_of_ne hτ.1 hn.1.symm, lt_of_le_of_ne hτ.2 hn.2⟩ hc'
        rcases h5 with rfl | rfl
        · obtain h6 := simp' ⟨hv0, hvv.le.trans hv1⟩ (Ioo_subset_Icc_self h3) (e.trans h)
          rw [← h6]; exact ⟨le_rfl, hvv.le⟩
        · obtain h6 := simp' ⟨hv0.trans hvv.le, hv1⟩ (Ioo_subset_Icc_self h3) (e'.trans h)
          rw [← h6]; exact ⟨hvv.le, le_rfl⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_bank.1 hz
    obtain ⟨h1, h2, -⟩ := bank_run hw hy
    obtain ⟨t₁, m1⟩ := nonempty_Ioo.2 h2.1
    obtain ⟨t₂, m2⟩ := nonempty_Ioo.2 h2.2
    rw [h1, hb]
    exact ⟨_, ⟨(hsub t₁ ⟨m1.1, m1.2.trans h2.2⟩).1.trans_lt m1.2, m2.1.trans_le (hsub t₂ ⟨h2.1.trans m2.1, m2.2⟩).2⟩, rfl⟩
  · intro z hz
    have hzr : z ∈ s.physicalRay := hs ▸ hq.2.2.2.2.2.1 hz
    have hzW : z ∉ W.trace := disjoint_left.1 hq.2.2.2.2.2.2.1 hz
    have hF := (hw.2 s).1.1
    have hcl : z ∈ w.F '' closure half := by
      rw [image_closure_of_isCompact isClosed_closure.isCompact hF.2, hF.1.2.2.1.image_eq, ← hU]; exact Lib.N6_6Region.base_closure hq hz
    obtain ⟨x, hx, rfl⟩ := hcl
    have hin := hw.2 s.opp
    rw [show walls (sideOf s) (fun _ : Fin 1 => W) s.opp = W from S12E1.wall_in s W] at hin
    by_cases hxh : x ∈ half
    · exact absurd (piece_half hw (hF.1.2.2.1.mapsTo hxh)) (S12G.shore_not_half (s := s) (subset_closure hzr))
    rcases Lib.N5_3Fin.closed_half_cases hx with rfl | ⟨a, ha, rfl⟩
    · exact absurd (by rw [hin.1.2.2]; exact Lib.N9_8.run_mem_trace W _) hzW
    have h0 : a.im = 0 := le_antisymm (not_lt.1 fun h1 => hxh ⟨a, h1, rfl⟩) ha
    have ea : a = (a.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rcases lt_trichotomy (s.sign * a.re) 0 with h1 | h1 | h1
    · have h2 : pt a = realPt (s.opp.sign * (-(s.sign * a.re))) := by
        rw [ea]
        show realPt _ = _
        congr 1; cases s <;> simp [Side.opp, Side.sign]
      refine absurd ?_ hzW
      rw [h2, hin.2.2.2.2.2.2.2 _ (show -(s.sign * a.re) > 0 by linarith)]; exact Lib.N9_8.run_mem_trace W _
    · have h2 : a.re = 0 := (mul_eq_zero.1 h1).resolve_left (S16C3B.sign_ne s)
      refine absurd ?_ hzW
      rw [ea, h2, Complex.ofReal_zero, hin.1.2.1]; exact Lib.N9_8.run_mem_trace W _
    · refine mem_bank.2 ⟨s.sign * a.re, h1, ?_⟩
      rw [← mul_assoc, S16C3B.sign_sq, one_mul, ea]; rfl

/-- Pieces on one side which share a point of the outer bank have one domain. -/
theorem shared (hc : Good W) (hw : PieceOn W s w) (hw' : PieceOn W s w') {z : Sph} (hz : z ∈ bank w.F s) (hz' : z ∈ bank w'.F s) : w.U = w'.U := by
  obtain ⟨q, hq, hs, hU, hb⟩ := bank_base hc hw
  obtain ⟨q', hq', hs', hU', hb'⟩ := bank_base hc hw'
  rw [hb] at hz; rw [hb'] at hz'
  have h1 := mem_image_of_mem heightOf hz
  have h2 := mem_image_of_mem heightOf hz'
  rw [height_base hc hq hs] at h1
  rw [height_base hc hq' hs'] at h2
  obtain ⟨f, l⟩ := left_contacts hq hs
  obtain ⟨f', l'⟩ := left_contacts hq' hs'
  have h3 : q.first < q'.last := ((contact_order hc).lt_iff_lt f l').1 (h1.1.trans h2.2)
  have h4 : q'.first < q.last := ((contact_order hc).lt_iff_lt f' l).1 (h2.1.trans h1.2)
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 (max_lt (lt_min hq.2.1 h3) (lt_min h4 hq'.2.1))
  rw [← hU, ← hU', dom_of_overlap hc hq hs hq' hs' ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩]

theorem same_bank (hc : Good W) (hw : PieceOn W s w) (hw' : PieceOn W s w') (h : w.U = w'.U) : bank w.F s ⊆ bank w'.F s := by
  obtain ⟨q, hq, -, hU, hb⟩ := bank_base hc hw
  obtain ⟨q', hq', -, hU', hb'⟩ := bank_base hc hw'
  rw [hb, hb']
  exact fun z hz => S12G.base_of_closure hq hq' hz (by rw [hU', ← h, ← hU]; exact Lib.N6_6Region.base_closure hq hz)

/-- Every real point off the chord is on the outer bank of a piece. -/
theorem ray_cover (hc : Good W) {r : ℝ} (hr : 0 < r) (h : realPt (s.sign * r) ∉ W.trace) : ∃ w, PieceOn W s w ∧ realPt (s.sign * r) ∈ bank w.F s := by
  have hG : Lib.N4_5I.Good W := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Lib.N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
  obtain ⟨q, hq, rfl, hb⟩ := S12G.exists_base hG (mem_ray s hr) h
  obtain ⟨w, hw, hU⟩ := S28C3.pocket_piece hc hq
  obtain ⟨q', hq', -, hU', hb'⟩ := bank_base hc hw
  exact ⟨w, hw, by rw [hb']; exact S12G.base_of_closure hq hq' hb (by rw [hU', hU]; exact Lib.N6_6Region.base_closure hq hb)⟩

end Bank

theorem conf_bead {p : Piece} (hp : IsPiece planeRegion (fun _ => A) p) : Conf (localCoord p.F) hWin ⊤ := by
  obtain ⟨-, h2, h3⟩ := S13C0.chart_fin (hp.2 .left).1 (bead_pole hp)
  exact ⟨h2, h3.injOn, fun z _ => mem_univ _⟩

theorem half_fin {W : Curve} {w : Piece} (hw : PieceOn W s w) : (∀ z ∈ H, w.F (pt z) = pt (localCoord w.F z)) ∧ Conf (localCoord w.F) hWin hWin := by
  obtain ⟨h1, h2, h3⟩ := S13C0.chart_fin (hw.2 .left).1 fun h => by obtain ⟨z, -, e⟩ := piece_half hw h; exact OnePoint.coe_ne_infty z e
  exact ⟨h1, h2, h3.injOn, fun z hz => by
    obtain ⟨u, hu, e⟩ := piece_half hw (show pt (localCoord w.F z) ∈ w.U from h3.mapsTo hz)
    exact OnePoint.coe_injective e ▸ hu⟩

/-- **The length on `A` of a piece `w'` of the other cut** is the length of one bead `m` of this cut over the times of `w'`; these are the times of the
points of the bank of one piece `w` in this bead. -/
theorem Cfg.read (X : Cfg γ h A B d c) (Y : Cfg γ h B A d' c') (hR : ∀ m, (d.out m).isSome → Rd γ (fieldAt d.out m)) {m' : ℕ}
    (hm' : (d'.out m').isSome) {w' : Piece} (hw' : PieceOn (c' m') s.opp w') {θ' : ℝ → ℝ} (T' : Tm (d'.piece m').F (c' m') A θ') {f' : HField}
    (hf : f' = chg γ hWin (localCoord w'.F) (fieldAt d'.out m')) (hd : ∃ t, diffuseSupport (Ioi 0) (bankLen γ f' t)) :
    ∃ m w, (d.out m).isSome ∧ PieceOn (c m) s w ∧ (d.piece m).F '' w.U = (d'.piece m').F '' w'.U ∧ ContinuousOn (θ' ∘ w'.u s) (Ioi 0) ∧
      (∀ x > 0, θ' (w'.u s x) ∈ Ioo (θ' (w'.a s)) (θ' (w'.b s))) ∧
      (∀ t ∈ Ioo (θ' (w'.a s)) (θ' (w'.b s)), ∃ r > 0, (d.piece m).u s r = t ∧ realPt (s.sign * r) ∈ bank w.F s) ∧
      (∀ r > 0, realPt (s.sign * r) ∈ bank w.F s → (d.piece m).u s r ∈ Ioo (θ' (w'.a s)) (θ' (w'.b s))) ∧
      ∀ E, MeasurableSet E → bankLen γ f' s ((θ' ∘ w'.u s) ⁻¹' E ∩ Ioi 0) =
        bankLen γ (fieldAt d.out m) s ((d.piece m).u s ⁻¹' (E ∩ Ioo (θ' (w'.a s)) (θ' (w'.b s))) ∩ Ioi 0) := by
  obtain ⟨m, w, hm, hw, e⟩ := X.link Y hm' hw'
  obtain ⟨κ, K, Kc⟩ := X.ray hm s
  obtain ⟨θ, T⟩ := X.chord hm
  obtain ⟨κ', K', -⟩ := Y.ray hm' s.opp
  have h1 := X.glue hm hw K T
  have h2 := Y.glue hm' hw' K' T'
  rw [AB_flip] at h2
  obtain ⟨α, hα, a1, -, a3, a4, a5⟩ := S13C0.determined (X.two.walls s) h1 h2 e pole_plane
  have hso : s ≠ s.opp := by cases s <;> simp [Side.opp]
  have ea : (S16C3A.glue (d'.piece m') w' s.opp κ' θ').a s = θ' (w'.a s) := by unfold S16C3A.glue; simp only [ite_eq_right hso]
  have eb : (S16C3A.glue (d'.piece m') w' s.opp κ' θ').b s = θ' (w'.b s) := by unfold S16C3A.glue; simp only [ite_eq_right hso]
  have eu : (S16C3A.glue (d'.piece m') w' s.opp κ' θ').u s = θ' ∘ w'.u s := by unfold S16C3A.glue; simp only [ite_eq_right hso]
  have eu' : (S16C3A.glue (d.piece m) w s κ θ).u s = κ ∘ w.u s := by unfold S16C3A.glue; simp only [ite_true]
  obtain ⟨-, -, -, -, uc, -, ui, -⟩ := h2.2 s
  obtain ⟨-, -, -, -, -, -, vi, -⟩ := h1.2 s
  have a3' := a3 s
  have a4' := congrFun a4 s
  have a5' := congrFun a5 s
  rw [ea] at a4'
  rw [eb] at a5'
  rw [eu', a4', a5'] at vi
  rw [eu', eu] at a3'
  rw [eu, ea, eb] at ui
  rw [eu] at uc
  set J := Ioo (θ' (w'.a s)) (θ' (w'.b s)) with hJ
  obtain ⟨-, -, -, -, pc, pm, -, -⟩ := (X.bead hm).2 s
  -- the point of the ray under a bank point of `w`
  have hray : ∀ y > 0, ∃ r > 0, w.F (realPt (s.sign * y)) = realPt (s.sign * r) ∧ (d.piece m).u s r = κ (w.u s y) := fun y hy => by
    obtain ⟨k1, -, k3⟩ := bank_run hw hy
    obtain ⟨r, hr, k4⟩ := of_physical (s := s) (S12E1.ray_open s ▸ mem_image_of_mem _ k3)
    exact ⟨r, hr, k1.trans k4, (Kc _ k3 r hr k4).symm⟩
  have hex : ∀ x : ℝ, ∃ r : ℝ, 0 < x → 0 < r ∧ w.F (realPt (s.sign * (x / α))) = realPt (s.sign * r) ∧ (d.piece m).u s r = θ' (w'.u s x) := fun x => by
    by_cases hx : 0 < x
    · obtain ⟨r, hr, k1, k2⟩ := hray (x / α) (div_pos hx hα)
      refine ⟨r, fun _ => ⟨hr, k1, k2.trans ?_⟩⟩
      have := a3' (x / α) (div_pos hx hα)
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hex
  have hmem : ∀ x > 0, θ' (w'.u s x) ∈ J := fun x hx => ui ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hx)
  refine ⟨m, w, hm, hw, e, uc, hmem, fun t ht => ?_, fun r hr hb => ?_, fun E hE => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (ui ▸ ht : t ∈ (θ' ∘ w'.u s) '' Ioi 0)
    obtain ⟨k1, k2, k3⟩ := hg x hx
    exact ⟨g x, k1, k3, mem_bank.2 ⟨x / α, div_pos hx hα, k2⟩⟩
  · obtain ⟨y, hy, k⟩ := mem_bank.1 hb
    obtain ⟨r', hr', k1, k2⟩ := hray y hy
    have : r' = r := mul_left_cancel₀ (S16C3B.sign_ne s) (Lib.N4_5D.realPt_inj (k1.symm.trans k))
    rw [← this, k2]
    exact vi ▸ mem_image_of_mem (κ ∘ w.u s) (show y ∈ Ioi (0 : ℝ) from hy)
  · -- the change of charts
    obtain ⟨f1, f2⟩ := half_fin hw
    obtain ⟨f1', f2'⟩ := half_fin hw'
    have hi : 0 < α⁻¹ := inv_pos.2 hα
    let ψ : ℂ → ℂ := localCoord w.F ∘ mulChart ((α⁻¹ : ℝ) : ℂ)
    have hψ : Conf ψ hWin hWin := f2.comp (conf_mul_half hi)
    have hfield : f' = chg γ hWin ψ (fieldAt d.out m) := by
      rw [hf, Y.field hm', X.field hm, chg_comp γ (conf_bead (Y.bead hm')) f2', chg_comp γ (conf_bead (X.bead hm)) hψ]
      refine S13C0.chg_congr h fun z hz => ?_
      have hz' : ((α⁻¹ : ℝ) : ℂ) * z ∈ H := (conf_mul_half hi).maps hz
      have k1 := a1 _ hz'
      have k2 : ((α : ℝ) : ℂ) * (((α⁻¹ : ℝ) : ℂ) * z) = z := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne', Complex.ofReal_one, one_mul]
      rw [k2] at k1
      have k3 : (d.piece m).F (w.F (pt (((α⁻¹ : ℝ) : ℂ) * z))) = (d'.piece m').F (w'.F (pt z)) := k1
      rw [f1 _ hz', f1' _ hz] at k3
      exact (congrArg value k3).symm
    have hB : MeasurableSet ((θ' ∘ w'.u s) ⁻¹' E ∩ Ioi 0) := meas_pre uc hE
    have himg : g '' ((θ' ∘ w'.u s) ⁻¹' E ∩ Ioi 0) = (d.piece m).u s ⁻¹' (E ∩ J) ∩ Ioi 0 := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨k1, -, k3⟩ := hg x hx.2
        exact ⟨by rw [mem_preimage, k3]; exact ⟨hx.1, hmem x hx.2⟩, k1⟩
      · rintro ⟨hr, hr0⟩
        obtain ⟨x, hx, k⟩ := (ui ▸ hr.2 : (d.piece m).u s r ∈ (θ' ∘ w'.u s) '' Ioi 0)
        obtain ⟨k1, -, k3⟩ := hg x hx
        exact ⟨x, ⟨by rw [mem_preimage, k]; exact hr.1, hx⟩, pm.injOn k1 hr0 (k3.trans k)⟩
    rw [hfield] at hd ⊢
    rw [← himg]
    refine (hR m hm).bank hψ (fun x hx => ?_) hd inter_subset_right hB (himg ▸ meas_pre pc (hE.inter measurableSet_Ioo))
    obtain ⟨k1, k2, -⟩ := hg x hx
    refine ⟨k1, ?_⟩
    have l1 : Tendsto (fun z : ℂ => pt (((α⁻¹ : ℝ) : ℂ) * z)) (𝓝[points hWin] ((s.sign * x : ℝ) : ℂ)) (𝓝[closure half] realPt (s.sign * (x / α))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have l2 : Continuous fun z : ℂ => pt (((α⁻¹ : ℝ) : ℂ) * z) := OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)
        have l3 := (l2.tendsto' ((s.sign * x : ℝ) : ℂ) (realPt (s.sign * (x / α))) (by
          show pt _ = pt _
          congr 1; push_cast; ring))
        exact l3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact subset_closure ⟨_, (conf_mul_half hi).maps hz, rfl⟩
    have l4 := ((hw.2 s).1.1.2 _ (Lib.N9_8.realPt_mem_closure_half (s.sign * (x / α)))).tendsto.comp l1
    rw [k2] at l4
    have l5 : ContinuousAt value (realPt (s.sign * g x)) :=
      (S08S1.continuousOn_value (A := {pole}ᶜ) (by simp)).continuousAt (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty _))
    exact l5.tendsto.comp l4

end MoT.S16C3A
