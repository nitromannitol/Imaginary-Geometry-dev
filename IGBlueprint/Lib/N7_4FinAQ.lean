import IGBlueprint.Lib.N7_4FinAP

/-!
# Node 7.4: the first passes on both sides, exposed before the middle line

`Upk k s q M`: the law of the arc of the first pass on the side `s` in the pocket of `M`.
`up_swapU`: one first pass exposed before the line. `two_up`: the first passes on both sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Side1 near seen realPt_mem sign_ne sign_opp realPt_zero)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {q : Profile}

/-- The starting state of the first pass, measurable in the line. -/
def SS (k : ℝ) (s : Side) (q : Profile) : Curve → Cst :=
  xinM k s (Curve.const (pt 0)) id 0 (N7_4Fin.can k (q.actual k))

theorem measurable_SS : Measurable (SS k s q) := measurable_xinM

/-- The law of the arc of the first pass in the pocket of a line. -/
def Upk (k : ℝ) (s : Side) (q : Profile) : Kernel Curve Curve := (UU k s).comap (SS k s q) measurable_SS

instance : IsFiniteKernel (Upk k s q) := by unfold Upk; infer_instance

theorem SS_uini {Z : Type} [MeasurableSpace Z] (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : q.required s)
    (hz : ∀ i, (q.wall s).diff i ≠ 0) {M : Curve} (hM : Line M) (hg : M ∈ Gd s) {F : Z × Curve → ℝ≥0∞}
    (hF : Measurable F) (n : ℕ) (z : Z) :
    VV k s F n (z, SS k s q M) = VV k s F n (z, uini k s (q.wall s) M) := by
  have hr := act_ready hk hq he
  have hc := can_facts hk.1 hr.1
  unfold SS
  rw [xinM_eq (out_start (hc.2.1.2 hr) hc.2.2.2) hM hg]
  exact xin_uini hk hq hs hz hM hg hF n z

theorem Upk_eq (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : q.required s)
    (hz : ∀ i, (q.wall s).diff i ≠ 0) {M : Curve} (hM : Line M) (hg : M ∈ Gd s) :
    Upk k s q M = UU k s (uini k s (q.wall s) M) := by
  unfold Upk
  rw [Kernel.comap_apply]
  exact UU_ext fun F hF n => SS_uini hk hq he hs hz hM hg hF n ()

/-- Almost every path of the restricted law is a good line on each required side. -/
theorem ae_res (hk : ordinary k) (hq : q.valid) (he : q.endsOK) :
    ∀ᵐ M ∂q.restricted k, Line M ∧ ∀ d, q.required d → M ∈ Gd d := by
  filter_upwards [ae_mid hk hq he] with M hM
  exact ⟨line_of hM.1.1 hM.1.2.2 hM.2.1 hM.1.2.1, fun d hd => ⟨hM.1.2.1, hM.2.1, hM.2.2.2 d hd⟩⟩

theorem up_form (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs : q.required s)
    (hz : ∀ i, (q.wall s).diff i ≠ 0) {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ M, ∫⁻ A, F (M, A) ∂Upk k s q M ∂q.restricted k =
      ⨆ n, ∫⁻ M, VV k s F n (M, uini k s (q.wall s) M) ∂q.restricted k := by
  have h1 : ∀ M, ∫⁻ A, F (M, A) ∂Upk k s q M = ⨆ n, VV k s F n (M, SS k s q M) := fun M => by
    unfold Upk
    rw [Kernel.comap_apply]
    exact UU_lint hF M _
  simp only [h1]
  have h2 : ∀ n, Measurable fun M => VV k s F n (M, SS k s q M) := fun n =>
    (measurable_VV hF n).comp (measurable_id.prodMk measurable_SS)
  rw [lintegral_iSup h2 (monotone_nat_of_le_succ fun n M => VV_mono F n _)]
  refine iSup_congr fun n => lintegral_congr_ae ?_
  filter_upwards [ae_res hk hq he] with M hM
  exact SS_uini hk hq he hs hz hM.1 (hM.2 s hs) hF n M

/-- **One first pass, exposed before the line.** -/
theorem up_swapU (hk : ordinary k) (hPL : HasPair k s) (hq : q.valid) (he : q.endsOK) (hs : q.required s)
    (hz : ∀ i, (q.wall s).diff i ≠ 0) {F F' : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (hF' : Measurable F')
    (hT : ∀ A, Thr k s q A → ∫⁻ m, F (m.map (ret s A), A) ∂(thr s q A).restricted k =
      ∫⁻ m, F' (m.map (ret s A), A) ∂(thr s q A).restricted k) :
    ∫⁻ M, ∫⁻ A, F (M, A) ∂Upk k s q M ∂q.restricted k =
      ∫⁻ M, ∫⁻ A, F' (M, A) ∂Upk k s q M ∂q.restricted k := by
  rw [up_form hk hq he hs hz hF, up_form hk hq he hs hz hF']
  exact iSup_congr fun n => up_swap hk hPL hq he hs hz hF hF' hT n

/-- **The first pass on the other side, beyond an arc.** -/
theorem Upk_tr (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hs' : q.required s.opp)
    (hz : ∀ i, (q.wall s.opp).diff i ≠ 0) {A : Curve} (hT : Thr k s q A) {m : Curve} (hm : Line m)
    (hg : m ∈ Gd s.opp) : Upk k s.opp q (m.map (ret s A)) =
      (Upk k s.opp (thr s q A) m).map fun c => imgB (bk (ret s A), c) := by
  have hf := kp_ret hT.side
  obtain ⟨hM, hG⟩ := hf.line hm hg
  rw [Upk_eq hk hq he hs' hz hM hG, Upk_eq hk hT.valid hT.ends hs' (hT.nz _ hs') hm hg]
  exact UU_tr hk hf hm hg (hq.1 _) hz (hT.valid.1 _) (hT.nz _ hs') (hT.opp hs')

theorem measurable_img (f : SphereMap) : Measurable fun c : Curve => imgB (bk f, c) :=
  measurable_imgB.comp measurable_prodMk_left

/-- **The first passes on both sides, exposed before the line.** -/
theorem two_up (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (hb : ∀ d, q.required d) (hz : ∀ d, ∀ i, (q.wall d).diff i ≠ 0) (s : Side) {G G' : Curve × Curve × Curve → ℝ≥0∞}
    (hG : Measurable G) (hG' : Measurable G') (h : ∀ A, Thr k s q A → ∀ B, Thr k s.opp (thr s q A) B →
      ∫⁻ m, G (m.map (ret s A ∘ ret s.opp B), A, B.map (ret s A)) ∂(thr s.opp (thr s q A) B).restricted k =
      ∫⁻ m, G' (m.map (ret s A ∘ ret s.opp B), A, B.map (ret s A)) ∂(thr s.opp (thr s q A) B).restricted k) :
    ∫⁻ M, ∫⁻ A, ∫⁻ B, G (M, A, B) ∂Upk k s.opp q M ∂Upk k s q M ∂q.restricted k =
      ∫⁻ M, ∫⁻ A, ∫⁻ B, G' (M, A, B) ∂Upk k s.opp q M ∂Upk k s q M ∂q.restricted k := by
  have hms : ∀ {G : Curve × Curve × Curve → ℝ≥0∞}, Measurable G →
      Measurable fun p : Curve × Curve => ∫⁻ B, G (p.1, p.2, B) ∂Upk k s.opp q p.1 := fun {G} hG =>
    Measurable.lintegral_kernel_prod_right' (κ := (Upk k s.opp q).comap Prod.fst measurable_fst)
      (f := fun x : (Curve × Curve) × Curve => G (x.1.1, x.1.2, x.2))
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  refine up_swapU hk (hPL s) hq he (hb s) (hz s) (hms hG) (hms hG') fun A hA => ?_
  have hE : Emb (ret s A) := hA.side.emb
  have tr : ∀ {G : Curve × Curve × Curve → ℝ≥0∞}, Measurable G →
      ∫⁻ m, ∫⁻ B, G (m.map (ret s A), A, B) ∂Upk k s.opp q (m.map (ret s A)) ∂(thr s q A).restricted k =
      ∫⁻ m, ∫⁻ B, G (imgB (bk (ret s A), m), A, imgB (bk (ret s A), B)) ∂Upk k s.opp (thr s q A) m
        ∂(thr s q A).restricted k := fun {G} hG => by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_res hk hA.valid hA.ends] with m hm
    have h1 : Measurable fun B => G (m.map (ret s A), A, B) :=
      hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [Upk_tr hk hq he (hb _) (hz _) hA hm.1 (hm.2 _ (hb _)), lintegral_map h1 (measurable_img _),
      imgB_bk (g := ret s A) hE.cont hm.1.sub]
  have hmt : ∀ {G : Curve × Curve × Curve → ℝ≥0∞}, Measurable G → Measurable fun p : Curve × Curve =>
      G (imgB (bk (ret s A), p.1), A, imgB (bk (ret s A), p.2)) := fun {G} hG =>
    hG.comp (((measurable_img _).comp measurable_fst).prodMk (measurable_const.prodMk
      ((measurable_img _).comp measurable_snd)))
  rw [tr hG, tr hG']
  refine up_swapU hk (hPL s.opp) hA.valid hA.ends (hb s.opp) (hA.nz _ (hb _)) (hmt hG) (hmt hG') fun B hB => ?_
  have fin : ∀ {G : Curve × Curve × Curve → ℝ≥0∞}, 
      ∫⁻ m, G (imgB (bk (ret s A), m.map (ret s.opp B)), A, imgB (bk (ret s A), B))
        ∂(thr s.opp (thr s q A) B).restricted k =
      ∫⁻ m, G (m.map (ret s A ∘ ret s.opp B), A, B.map (ret s A)) ∂(thr s.opp (thr s q A) B).restricted k :=
    fun {G} => by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_res hk hB.valid hB.ends] with m hm
      have hK : IsCompact (closure half) := isClosed_closure.isCompact
      have hR : Emb (ret s.opp B) := hB.side.emb
      show G (imgB (bk (ret s A), m.map (ret s.opp B)), A, imgB (bk (ret s A), B)) = _
      rw [imgB_bk (g := ret s A) hE.cont (sub_map hm.1.sub hR), imgB_bk (g := ret s A) hE.cont hB.side.walk.sub,
        N17_2Chart.map_map hK hK hm.1.sub hR.cont hR.maps hE.cont]
  exact fin.trans ((h A hA B hB).trans fin.symm)

/-! ### The second pass -/

theorem measurable_dst (u : Wall) : Measurable fun p : Curve × Curve => (st0 (dwd k s u p) : Cst) :=
  measurable_const.prodMk (measurable_dwd.prodMk measurable_const)

/-- The law of the arc of the second pass, given the line and the first arc. -/
def Dnk (k : ℝ) (s : Side) (u : Wall) : Kernel (Curve × Curve) Curve :=
  (UU k s.opp).comap (fun p => st0 (dwd k s u p)) (measurable_dst u)

instance {u : Wall} : IsFiniteKernel (Dnk k s u) := by unfold Dnk; infer_instance

/-- **The walks in the pocket of a line**, one after the other. -/
theorem buf_lint (hk : ordinary k) {u : Wall} (hu : u.valid) {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ)
    {M : Curve} (hM : Line M) (hg : M ∈ Gd s) : ∫⁻ x, Φ (M, x) ∂bufferedWalks k s u M =
      ∫⁻ A, ∫⁻ D, GP s Φ ((M, A), D) ∂Dnk k s u (M, A) ∂UU k s (uini k s u M) := by
  have h1 : ∀ p, ∫⁻ D, GP s Φ (p, D) ∂Dnk k s u p = ⨆ m, Dp k s u Φ m p := fun p => by
    unfold Dnk
    rw [Kernel.comap_apply]
    exact UU_lint (measurable_GP hΦ) p _
  simp only [h1]
  have h2 : ∀ m, Measurable fun A => Dp k s u Φ m (M, A) := fun m =>
    (measurable_Dp hΦ m).comp measurable_prodMk_left
  rw [buf_sup hk hu hΦ hM hg, lintegral_iSup h2 (monotone_nat_of_le_succ fun m A => VV_mono _ m _)]
  exact iSup_congr fun m => (UU_lint (measurable_Dp hΦ m) M _).symm

/-- **The second pass is a first pass in a region beyond the first arc.** -/
theorem dn_turn (hk : ordinary k) {u : Wall} {m A : Curve} {f : SphereMap} (hf : Emb f) (hm : Line m) (hg : m ∈ Gd s)
    (hML : Line (m.map f)) (hMg : m.map f ∈ Gd s) {A' : Curve} (hA' : Side1 s A' (incident A' s.opp.sign))
    (hAA : A'.map (pk s (m.map f)).chart = A) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hE : EqOn (f ∘ (pk s m).chart) ((pk s (m.map f)).chart ∘ ret s A' ∘ dilation a₀) (closure half)) {wT : Wall}
    (hv : wT.valid) (hz : ∀ i, wT.diff i ≠ 0)
    (hown : ∃ S : Set ℝ, S.Finite ∧ ∀ r ∉ S, 0 < r → wT.val r = seen s u f (s.sign * r))
    {Φ : Curve × WalkPair → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ D, GP s Φ ((m.map f, A), D) ∂Dnk k s u (m.map f, A) =
      ∫⁻ D, turF f A Φ (changeEnds m, D) ∂UU k s.opp (uini k s.opp wT.flip (changeEnds m)) := by
  unfold Dnk
  rw [Kernel.comap_apply, UU_lint (measurable_GP hΦ) _ _, UU_lint (measurable_turF hΦ) _ _]
  exact iSup_congr fun j => dp_turn hk hf hm hg hML hMg hA' hAA ha₀ hE hv hz hown hΦ j

/-! ### Reversal -/

theorem turned_req (d : Side) : q.turned.required d ↔ q.required d.opp := by
  unfold Profile.required Profile.turned
  rcases q.one with _ | e
  · simp
  · cases d <;> cases e <;> simp [Side.opp]

/-- **The reversal of the restricted law.** -/
theorem rev_restricted (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (ht : q.turned.valid)
    (he' : q.turned.endsOK) : ∃ a : ℝ≥0, 0 < a ∧ (q.restricted k).map changeEnds = a • q.turned.restricted k := by
  obtain ⟨-, -, -, ⟨a, ha, h1⟩, h2⟩ := IGBlueprint.n7_2 k q hk hq
  obtain ⟨-, -, b, hb, h3⟩ := h2 he
  obtain ⟨-, -, -, -, h4⟩ := IGBlueprint.n7_2 k q.turned hk ht
  obtain ⟨-, -, c, hc, h5⟩ := h4 he'
  have h6 : (q.weighted k).map changeEnds = a • q.turned.weighted k := h1
  rw [h3, h5, Measure.map_smul _ N17_2Rev.measurable_changeEnds.aemeasurable, smul_smul] at h6
  refine ⟨b⁻¹ * (a * c), mul_pos (inv_pos.2 hb) (mul_pos ha hc), ?_⟩
  rw [mul_smul, ← h6, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

end IGBlueprint.Lib.N7_4Fin
