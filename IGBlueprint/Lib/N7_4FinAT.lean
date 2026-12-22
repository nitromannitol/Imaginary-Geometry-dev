import IGBlueprint.Lib.N7_4FinAS

/-!
# Node 7.4: the exposure of all four arcs, for two required sides

`two_core`: two payoffs with the same means over the last region have the same means over the first line and
the walks in both of its pockets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 near seen realPt_mem sign_ne sign_opp realPt_zero)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {q : Profile}

/-- The mean over the second arcs on both sides. -/
def I2 (k : ℝ) (q : Profile) (G : Curve × Walks → ℝ≥0∞) (p : Curve × Curve × Curve) : ℝ≥0∞ :=
  ∫⁻ D, ∫⁻ E, G (p.1, (wp .left ((p.1, p.2.1), D), wp .right ((p.1, p.2.2), E)))
    ∂Dnk k .right (q.wall .right) (p.1, p.2.2) ∂Dnk k .left (q.wall .left) (p.1, p.2.1)

theorem measurable_I2 {G : Curve × Walks → ℝ≥0∞} (hG : Measurable G) : Measurable (I2 k q G) := by
  have h1 : Measurable fun x : (Curve × Curve × Curve) × Curve =>
      ∫⁻ E, G (x.1.1, (wp .left ((x.1.1, x.1.2.1), x.2), wp .right ((x.1.1, x.1.2.2), E)))
        ∂Dnk k .right (q.wall .right) (x.1.1, x.1.2.2) := by
    have hm : Measurable fun x : (Curve × Curve × Curve) × Curve => (x.1.1, x.1.2.2) := by fun_prop
    refine Measurable.lintegral_kernel_prod_right' (κ := (Dnk k .right (q.wall .right)).comap _ hm)
      (f := fun y : ((Curve × Curve × Curve) × Curve) × Curve =>
        G (y.1.1.1, (wp .left ((y.1.1.1, y.1.1.2.1), y.1.2), wp .right ((y.1.1.1, y.1.1.2.2), y.2)))) ?_
    refine hG.comp (Measurable.prodMk (by fun_prop) (Measurable.prodMk (measurable_wp.comp (by fun_prop))
      (measurable_wp.comp (by fun_prop))))
  have hm : Measurable fun x : Curve × Curve × Curve => (x.1, x.2.1) := by fun_prop
  exact Measurable.lintegral_kernel_prod_right' (κ := (Dnk k .left (q.wall .left)).comap _ hm) h1

/-- **The walks on both sides**: first both first arcs, then both second arcs. -/
theorem both_lint (hk : ordinary k) (hq : q.valid) (he : q.endsOK) (hb : ∀ d, q.required d)
    (hz : ∀ d, ∀ i, (q.wall d).diff i ≠ 0) {G : Curve × Walks → ℝ≥0∞} (hG : Measurable G) {M : Curve}
    (hM : Line M) (hg : ∀ d, M ∈ Gd d) [SFinite (bufferedWalks k .right (q.wall .right) M)] :
    ∫⁻ x, ∫⁻ y, G (M, (x, y)) ∂bufferedWalks k .right (q.wall .right) M ∂bufferedWalks k .left (q.wall .left) M =
      ∫⁻ A, ∫⁻ B, I2 k q G (M, A, B) ∂Upk k .right q M ∂Upk k .left q M := by
  have hGM : Measurable fun w : Walks => G (M, w) := hG.comp measurable_prodMk_left
  have h1 : Measurable fun x : WalkPair => ∫⁻ y, G (M, (x, y)) ∂bufferedWalks k .right (q.wall .right) M :=
    hGM.lintegral_prod_right'
  rw [side_lint hk hq he (hb .left) (hz .left) h1 hM (hg .left)]
  refine lintegral_congr fun A => ?_
  have h2 : ∀ x : WalkPair, ∫⁻ y, G (M, (x, y)) ∂bufferedWalks k .right (q.wall .right) M =
      ∫⁻ B, ∫⁻ E, G (M, (x, wp .right ((M, B), E))) ∂Dnk k .right (q.wall .right) (M, B) ∂Upk k .right q M :=
    fun x => side_lint hk hq he (hb .right) (hz .right) (h := fun y => G (M, (x, y)))
      (hGM.comp measurable_prodMk_left) hM (hg .right)
  simp only [h2]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  have hm : Measurable fun x : Curve × Curve => (M, x.2) := by fun_prop
  refine Measurable.lintegral_kernel_prod_right' (κ := (Dnk k .right (q.wall .right)).comap _ hm)
    (f := fun y : (Curve × Curve) × Curve => G (M, (wp .left ((M, A), y.1.1), wp .right ((M, y.1.2), y.2)))) ?_
  exact hGM.comp (Measurable.prodMk (measurable_wp.comp (by fun_prop)) (measurable_wp.comp (by fun_prop)))

/-- The payoff of the last region. -/
def F2 (G : Curve × Walks → ℝ≥0∞) (A B C E m : Curve) : ℝ≥0∞ :=
  let f := ret .left A ∘ ret .right B
  G (imgB (bk f, changeEnds (m.map (ret .right C ∘ ret .left E))), ((A, imgB (bk (f ∘ exchange), C)),
    (B.map (ret .left A), imgB (bk (f ∘ exchange), E.map (ret .right C)))))

/-- **Two required sides**: the exposure of the four arcs before the line. -/
theorem two_core (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (hb : ∀ d, q.required d) (hz : ∀ d, ∀ i, (q.wall d).diff i ≠ 0)
    (hsf : ∀ M, Line M → (∀ d, M ∈ Gd d) → SFinite (bufferedWalks k .right (q.wall .right) M))
    {G G' : Curve × Walks → ℝ≥0∞} (hG : Measurable G) (hG' : Measurable G')
    (h : ∀ A B C E, Side1 .left A (incident A Side.right.sign) → Side1 .right B (incident B Side.left.sign) →
      Side1 .right C (incident C Side.left.sign) → Side1 .left E (incident E Side.right.sign) →
      ∫⁻ m, F2 G A B C E m ∂(ZP (q.one.map Side.opp) q.r).restricted k =
        ∫⁻ m, F2 G' A B C E m ∂(ZP (q.one.map Side.opp) q.r).restricted k) :
    ∫⁻ M, ∫⁻ x, ∫⁻ y, G (M, (x, y)) ∂bufferedWalks k .right (q.wall .right) M
        ∂bufferedWalks k .left (q.wall .left) M ∂q.restricted k =
      ∫⁻ M, ∫⁻ x, ∫⁻ y, G' (M, (x, y)) ∂bufferedWalks k .right (q.wall .right) M
        ∂bufferedWalks k .left (q.wall .left) M ∂q.restricted k := by
  have form : ∀ {G : Curve × Walks → ℝ≥0∞}, Measurable G →
      ∫⁻ M, ∫⁻ x, ∫⁻ y, G (M, (x, y)) ∂bufferedWalks k .right (q.wall .right) M
        ∂bufferedWalks k .left (q.wall .left) M ∂q.restricted k =
        ∫⁻ M, ∫⁻ A, ∫⁻ B, I2 k q G (M, A, B) ∂Upk k .right q M ∂Upk k .left q M ∂q.restricted k := fun {G} hG => by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_res hk hq he] with M hM
    have := hsf M hM.1 fun d => hM.2 d (hb d)
    exact both_lint hk hq he hb hz hG hM.1 fun d => hM.2 d (hb d)
  rw [form hG, form hG']
  refine two_up hk hPL hq he hb hz .left (measurable_I2 hG) (measurable_I2 hG') fun A hA B hB => ?_
  -- the region beyond both first arcs, turned around
  set q₁ := thr .left q A with hq₁
  set q₂ := thr Side.left.opp q₁ B with hq₂
  have hb₂ : ∀ d, q₂.required d := hb
  have hn₂ : ∀ d, q₂.required d → ∀ r, 0 ≤ r → (q₂.wall d).val r ≤ 0 := fun d _ => by
    cases d
    · exact thr_other (s := .right) hB (hb _) (Q := fun x => x ≤ 0) hA.np
    · exact hB.np
  obtain ⟨t1, t2, t3, t4⟩ := turn_facts hB.valid hB.nz hn₂
  set T := q₂.turned with hTd
  have hbT : ∀ d, T.required d := fun d => (turned_req d).2 (hb₂ _)
  obtain ⟨a, -, ha⟩ := rev_restricted hk hB.valid hB.ends t1 t2
  have kA : Kp .right (ret .left A) := kp_ret hA.side
  have kB : Kp .left (ret .right B) := kp_ret (s := .right) hB.side
  set f := ret .left A ∘ ret .right B with hf
  have hE : Emb f := kA.emb.comp kB.emb
  have h1 : Beh .left (q.wall .left) f A (q₂.wall .left) :=
    beh_right (beh_self hA (hb _)) kB (hB.valid.1 _) (hB.nz _ (hb _)) (hB.opp (hb _))
  have h2 : Beh .right (q.wall .right) f (B.map (ret .left A)) (q₂.wall .right) :=
    beh_left (beh_self (s := .right) hB (hb _)) kA (hA.opp (hb _))
  let W (G : Curve × Walks → ℝ≥0∞) (p : Curve × Curve × Curve) : ℝ≥0∞ :=
    G (imgB (bk f, changeEnds p.1), ((A, imgB (bk (f ∘ exchange), p.2.1)),
      (B.map (ret .left A), imgB (bk (f ∘ exchange), p.2.2))))
  have hW : ∀ {G : Curve × Walks → ℝ≥0∞}, Measurable G → Measurable (W G) := fun {G} hG => by
    refine hG.comp (Measurable.prodMk ((measurable_img _).comp (N17_2Rev.measurable_changeEnds.comp measurable_fst))
      (Measurable.prodMk (measurable_const.prodMk ((measurable_img _).comp (measurable_fst.comp measurable_snd)))
        (measurable_const.prodMk ((measurable_img _).comp (measurable_snd.comp measurable_snd)))))
  have turn : ∀ {G : Curve × Walks → ℝ≥0∞}, Measurable G →
      ∫⁻ m, I2 k q G (m.map f, A, B.map (ret .left A)) ∂q₂.restricted k =
        a * ∫⁻ m, ∫⁻ D, ∫⁻ E, W G (m, D, E) ∂Upk k .left T m ∂Upk k .right T m ∂T.restricted k := fun {G} hG => by
    have hH : Measurable fun m => ∫⁻ D, ∫⁻ E, W G (m, D, E) ∂Upk k .left T m ∂Upk k .right T m := by
      have h3 : Measurable fun p : Curve × Curve => ∫⁻ E, W G (p.1, p.2, E) ∂Upk k .left T p.1 :=
        Measurable.lintegral_kernel_prod_right' (κ := (Upk k .left T).comap Prod.fst measurable_fst)
          (f := fun x : (Curve × Curve) × Curve => W G (x.1.1, x.1.2, x.2)) ((hW hG).comp (by fun_prop))
      exact Measurable.lintegral_kernel_prod_right' (κ := Upk k .right T) h3
    have h3 : ∫⁻ m, ∫⁻ D, ∫⁻ E, W G (m, D, E) ∂Upk k .left T m ∂Upk k .right T m ∂(q₂.restricted k).map changeEnds =
        a * ∫⁻ m, ∫⁻ D, ∫⁻ E, W G (m, D, E) ∂Upk k .left T m ∂Upk k .right T m ∂T.restricted k := by
      rw [ha, lintegral_smul_measure]; rfl
    rw [← h3, lintegral_map hH N17_2Rev.measurable_changeEnds]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_res hk hB.valid hB.ends] with m hm
    have gl := hm.2 .left (hb _)
    have gr := hm.2 .right (hb _)
    obtain ⟨e1, e2⟩ := ends_line hm.1 gl
    obtain ⟨-, e3⟩ := ends_line hm.1 gr
    have hGM : Measurable fun w : Walks => G (m.map f, w) := hG.comp measurable_prodMk_left
    have i1 : ∀ x : WalkPair, ∫⁻ E, G (m.map f, (x, wp .right ((m.map f, B.map (ret .left A)), E)))
          ∂Dnk k .right (q.wall .right) (m.map f, B.map (ret .left A)) =
        ∫⁻ E, G (m.map f, (x, (B.map (ret .left A), imgB (bk (f ∘ exchange), E)))) ∂Upk k .left T (changeEnds m) :=
      fun x => by
        rw [Upk_eq hk t1 t2 (hbT .left) (t3 _ (hbT _)) e1 e3]
        exact beh_walk (s := .right) hk h2 hm.1 gr (h := fun y => G (m.map f, (x, y)))
          (hGM.comp measurable_prodMk_left)
    have hx : Measurable fun x : WalkPair => ∫⁻ E, G (m.map f, (x, (B.map (ret .left A), imgB (bk (f ∘ exchange), E))))
        ∂Upk k .left T (changeEnds m) := by
      refine Measurable.lintegral_prod_right' (f := fun p : WalkPair × Curve =>
        G (m.map f, (p.1, (B.map (ret .left A), imgB (bk (f ∘ exchange), p.2))))) ?_
      exact hGM.comp (measurable_fst.prodMk (measurable_const.prodMk ((measurable_img _).comp measurable_snd)))
    have i2 := beh_walk (s := .left) hk h1 hm.1 gl hx
    show ∫⁻ D, ∫⁻ E, G (m.map f, (wp .left ((m.map f, A), D), wp .right ((m.map f, B.map (ret .left A)), E)))
      ∂Dnk k .right (q.wall .right) (m.map f, B.map (ret .left A)) ∂Dnk k .left (q.wall .left) (m.map f, A) = _
    simp only [i1]
    refine i2.trans ?_
    rw [Upk_eq hk t1 t2 (hbT .right) (t3 _ (hbT _)) e1 e2]
    refine lintegral_congr fun D => lintegral_congr fun E => ?_
    show _ = G (imgB (bk f, changeEnds (changeEnds m)), _)
    rw [img_ends hE hm.1]
  refine (turn hG).trans (Eq.trans ?_ (turn hG').symm)
  congr 1
  refine two_up hk hPL t1 t2 hbT (fun d => t3 d (hbT d)) .right (hW hG) (hW hG') fun C hC E hE' => ?_
  have hZ : thr .left (thr .right T C) E = ZP (q.one.map Side.opp) q.r := zero_of hE' fun d _ => by
    cases d
    · exact thr_zero hE' (thr_other (s := .right) hC (hbT _) (Q := fun x => 0 ≤ x) (t4 _ (hbT _)))
    · exact thr_other hE' (hbT _) (Q := fun x => x = 0) (thr_zero hC (t4 _ (hbT _)))
  have := h A B C E hA.side hB.side hC.side hE'.side
  rw [← hZ] at this
  exact this

end IGBlueprint.Lib.N7_4Fin
