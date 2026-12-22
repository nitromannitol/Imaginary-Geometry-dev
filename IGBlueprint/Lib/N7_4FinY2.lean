import IGBlueprint.Lib.N7_4FinY
import IGBlueprint.Lib.N7_4FinS
import IGBlueprint.Lib.N7_4FinV
import IGBlueprint.Lib.N7_4FinT

/-!
# Node 7.4: the state after a piece is a starting state in the region beyond this piece

`match_next`: the value of the pass after a piece in the pocket of the first line equals the value of the
pass started afresh in the region beyond this piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Cst Emb Fit Side1 Stop Trav Cls realPt_mem realPt_inj sign_ne sign_opp realPt_zero shut)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk bk_congr ch arcOf actS conS sit nxt mvW)
open IGBlueprint.Lib.N3_2 (fillChart)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ}

/-- The starting state of a pass. -/
def st0 (v : Word) : Cst := (Curve.const (pt 0), v, bk id)

theorem ch_st0 (v : Word) : EqOn (ch (st0 v)) id (closure half) := fill_bk continuousOn_id

theorem inw_st0 {v : Word} (hc : Cls k s v) : Inw k s (st0 v) :=
  ⟨N8_1Fin.trav_congr (N7_3Fin.trav_id s) (ch_st0 v), N8_2Fin.Rel.refl hc.1 hc.2⟩

/-- The state of the pass in the pocket of `m`, seen through `g`, after the path `P`. -/
def xin (k : ℝ) (s : Side) (P : Curve) (g : SphereMap) (e : ℝ) (w : Word) (m : Curve) : Cst :=
  pre P (g ∘ pkc s e m) (st0 (iw k s w e m))

theorem dil_mem {d : ℝ} (hd : 0 < d) : MapsTo (dilation d) (closure half) (closure half) :=
  N8_1Fin.dilation_mem hd

theorem emb_dil {d : ℝ} (hd : 0 < d) : Emb (dilation d) := by
  rw [N17_2Chart.dilation_eq]; exact Emb.aff hd 0

/-- Dilations keep the charts of walks. -/
theorem trav_dil {f : SphereMap} {P : Curve} (h : Trav s f P) {d : ℝ} (hd : 0 < d) :
    Trav s (f ∘ dilation d) P where
  walk := h.walk
  simple := h.simple
  emb := h.emb.comp (emb_dil hd)
  real := by
    obtain ⟨g, hg, hm⟩ := h.real
    have h1 : ∀ x, 0 ≤ s.sign * x → 0 ≤ s.sign * (d * x) := fun x hx => by
      rw [mul_left_comm]; exact mul_nonneg hd.le hx
    refine ⟨fun x => g (d * x), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rw [Function.comp_apply, dil_real, hg _ (h1 x hx)]
    · exact hm (h1 x hx) (h1 y hy) (mul_lt_mul_of_pos_left hxy hd)
  left := by
    rw [image_comp]
    have h1 : dilation d '' shut s = shut s := by
      ext p
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨d * x, ?_, (dil_real d x).symm⟩
        show s.sign * (d * x) ≤ 0
        rw [mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos hd.le hx
      · rintro ⟨x, hx, rfl⟩
        refine ⟨realPt (d⁻¹ * x), ⟨d⁻¹ * x, ?_, rfl⟩, ?_⟩
        · show s.sign * (d⁻¹ * x) ≤ 0
          rw [mul_left_comm]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hd).le hx
        · rw [dil_real, mul_inv_cancel_left₀ hd.ne']
    rw [h1, h.left]
  tip := by
    rw [Function.comp_apply, ← realPt_zero, dil_real, mul_zero, realPt_zero]
    exact h.tip

theorem pkc_zero {m : Curve} (hm : Line m) (hg : m ∈ Gd s) {x₀ : ℝ} (hx : (pk s m).chart (realPt x₀) = realPt e) :
    pkc s e m (pt 0) = realPt e := by
  rw [← realPt_zero, pkc_eq hm hg hx (realPt_mem 0)]
  show (pk s m).chart (aff 1 x₀ (realPt 0)) = _
  rw [aff_real, zero_add, hx]

theorem map_ident (c : Curve) : c.map id = c := by
  show Curve.ofFun c.run = c
  rw [N1_2.ofFun_eq_ofRaw (q := c.rep) fun u => (N1_2.run_eq_rep c u).symm, N17_2Chart.ofRaw_rep]

theorem const_map (p : Sph) (f : SphereMap) : (Curve.const p).map f = Curve.const (f p) :=
  N17_2Chart.ofFun_congr fun u => congrArg f (N42_1Fin.const_run p u u.2)

/-- Remote real points are off a closed set without the point at infinity. -/
theorem far_free {K : Set Sph} (hK : IsClosed K) (hp : pole ∉ K) :
    ∃ C : ℝ, ∀ v, C < s.sign * v → realPt v ∉ K := by
  have h1 : Tendsto (fun x : ℝ => realPt x) (comap abs atTop) (𝓝 pole) :=
    N9_3Fin.tendsto_realPt tendsto_comap
  have h2 := h1.eventually (hK.isOpen_compl.mem_nhds hp)
  obtain ⟨R, -, hR⟩ := (atTop_basis.comap abs).eventually_iff.1 h2
  refine ⟨R, fun v hv => hR ?_⟩
  show R ≤ |v|
  refine hv.le.trans ?_
  cases s
  · simp only [Side.sign]; rw [neg_one_mul]; exact neg_le_abs v
  · simp only [Side.sign]; rw [one_mul]; exact le_abs_self v

variable {P : Curve} {g : SphereMap}

/-- **The state after a piece.** -/
theorem match_next (hk : ordinary k) {F : Curve × Curve → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (z : Curve)
    (hg : ContinuousOn g (closure half)) (hP : P.finish = g (realPt e)) {m : Curve} (hm : Line m) (hgm : m ∈ Gd s)
    {x₀ : ℝ} (hx : (pk s m).chart (realPt x₀) = realPt e) (hc : Cls k s (wdOf k (hin k s w m) x₀)) {a : Stage}
    (ha : Fit s (wdOf k (hin k s w m) x₀) a) (hl : a.life ≠ ⊤) {a₂ : Stage} {y₁ : ℝ} {J : Finset ℝ}
    (hB : Byd k s w e a₂ y₁ J) (ha₂ : Fit s (oword k s w e) a₂) (hl₂ : a₂.life ≠ ⊤) {o : ℝ}
    (hoy : s.sign * o ≤ s.sign * y₁) {m' : Curve} (hm' : Line m') (hgm' : m' ∈ Gd s)
    (hmm : m = m'.map (phi s e a₂ o)) (hY : a.path.map (pkc s e m) = a₂.path.map (aff 1 e)) {x₁ : ℝ}
    (hx₁ : (pk s m').chart (realPt x₁) = realPt (-o))
    (hc' : Cls k s (wdOf k (hin k s (wdOf k (hout k s (oword k s w e) a₂) o) m') x₁)) :
    VV k s F n (z, actS (xin k s P g e w m) a) =
      VV k s F n (z, xin k s (P.join ((a₂.path.map (aff 1 e)).map g)) (g ∘ phi s e a₂ o) (-o)
        (wdOf k (hout k s (oword k s w e) a₂) o) m') := by
  have hk0 := hk.1
  set w' := wdOf k (hout k s (oword k s w e) a₂) o with hw'
  have hi := iw_eq (w := w) hk0 hm hgm hx
  have hi' := iw_eq (w := w') hk0 hm' hgm' hx₁
  set v := wdOf k (hin k s w m) x₀ with hv
  set v' := wdOf k (hin k s w' m') x₁ with hv'
  have hE := pkc_emb hm hgm hx
  have hE' := pkc_emb hm' hgm' hx₁
  have hφ := emb_phi hB (e := e) o
  set κ := g ∘ pkc s e m with hκ
  have cκ : ContinuousOn κ (closure half) := hg.comp hE.cont hE.maps
  have hPκ : P.finish = κ (pt 0) := by rw [hκ, Function.comp_apply, pkc_zero hm hgm hx, hP]
  obtain ⟨xs, hX, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  have hI := inw_st0 hc
  have hI' := inw_st0 hc'
  have hIy : Inw k s (actS (st0 v) a) := inw_act hk hI ha hl
  -- the two charts of the region
  obtain ⟨r1, r2, r3, S, hS, r4⟩ := rgn_in hk0 hm hgm hx ha hl
  obtain ⟨q1, q2, q3, S', hS', q4⟩ := rgn_out hk0 ha₂ hl₂ hB hoy hm' hgm' hx₁
  rw [← hmm, ← hY] at q1 q4
  rw [← hY] at q3
  set F₁ := pkc s e m ∘ a.zipChart a.life.toNNReal with hF₁
  set G := phi s e a₂ o ∘ pkc s (-o) m' with hG
  have hKc : IsClosed (m.trace ∪ (a.path.map (pkc s e m)).trace) :=
    (N9_8.isClosed_trace m).union (N9_8.isClosed_trace _)
  have hYp : pole ∉ (a.path.map (pkc s e m)).trace := by
    obtain ⟨-, -, f2⟩ := N7_3Fin.map_facts hX.walk.sub hE.cont
    rw [f2]
    rintro ⟨p, hp, h⟩
    rw [← hE.inf] at h
    exact hX.pole_tr (hE.inj (hX.walk.sub hp) N17_2Chart.pole_mem h ▸ hp)
  obtain ⟨C, hC⟩ := far_free (s := s) (N9_8.isClosed_trace _) hYp
  obtain ⟨x, y, u, hu, hxu, hyu⟩ := far_common r1.emb q1.emb r2 q2 (max C 0)
  have huK : realPt u ∉ m.trace ∪ (a.path.map (pkc s e m)).trace := by
    rintro (h | h)
    · exact disjoint_left.1 hgm.2.2 h ⟨u, (le_max_right _ _).trans_lt hu, rfl⟩
    · exact hC u ((le_max_left _ _).trans_lt hu) h
  obtain ⟨d, hd, hFG⟩ := dil_of_region r1 q1 hKc huK hxu hyu (r3.trans q3.symm)
  -- the intermediate states
  set y₀ := actS (st0 v) a with hy₀
  have hchy : EqOn (ch y₀) (a.zipChart a.life.toNNReal) (closure half) := fun p hp => by
    have h1 := N8_1Fin.ch_bk (N8_1Fin.comp_cont (N8_1Fin.ch_cont (st0 v)) hX.emb) (arcOf (st0 v) a.path)
      (a.reword v a.life.toNNReal) hp
    exact h1.trans (ch_st0 v (hX.emb.maps hp))
  set δ : ℝ≥0 := ⟨d, hd.le⟩ with hδ
  have hδ0 : 0 < δ := hd
  have hid := inv_pos.2 hd
  set y₁' : Cst := (y₀.1, mvW (mT δ hδ0) y₀.2.1, bk (ch y₀ ∘ dilation d⁻¹)) with hy₁'
  set y₂ : Cst := (y₀.1, v', bk (ch y₀ ∘ dilation d⁻¹)) with hy₂
  have hcD : ContinuousOn (ch y₀ ∘ dilation d⁻¹) (closure half) :=
    (N8_1Fin.ch_cont y₀).comp (emb_dil hid).cont (dil_mem hid)
  have hT2 : Trav s (ch y₂) y₀.1 := N8_1Fin.trav_congr (trav_dil hIy.trav hid) (N8_1Fin.ch_bk hcD _ _)
  have hI2 : Inw k s y₂ := ⟨hT2, N8_2Fin.Rel.refl hc'.1 hc'.2⟩
  have hrel : N8_2Fin.Rel k s v' (mvW (mT δ hδ0) y₀.2.1) := by
    refine rel_of_heights hk0 hc'.1 (N8_1Fin.mvW_ordered (mT_zero hδ0) hIy.ord) (gen_wdOf hk0 _ _)
      (gen_dil ?_ hδ0) ?_ hc'.2
    · obtain ⟨xb, Sb, wb, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
      show Gen s (a.reword v a.life.toNNReal)
      rw [wb]
      exact gen_pushed (gen_wdOf hk0 _ _) hc.1 Sb.drv Sb.lnd
    · refine ⟨S' ∪ (fun y => d⁻¹ * y + 0) ⁻¹' S, hS'.union (finite_affine hid.ne' 0 hS), fun y hy => ?_⟩
      simp only [mem_union, not_or, mem_preimage, add_zero] at hy
      have h1 := q4 y hy.1
      have h2 := r4 (d⁻¹ * y) hy.2
      have h3 : F₁ (realPt (d⁻¹ * y)) = G (realPt y) := by
        rw [hFG (realPt_mem _), Function.comp_apply, dil_real, mul_inv_cancel_left₀ hd.ne']
      rw [h3] at h2
      have h4 : (mvW (mT δ hδ0) y₀.2.1).heights k y = y₀.2.1.heights k (d⁻¹ * y) := heights_wdil hd _ _
      rw [h4]
      exact h1.unique h2
  have hI1 : Inw k s y₁' := ⟨hT2, N8_2Fin.Rel.refl hrel.ord' fun r hr => hrel.cum _ r hr ▸ hrel.opp r hr⟩
  -- the values
  have e1 : actS (pre P κ (st0 v)) a = pre P κ y₀ :=
    Prod.ext (arcOf_pre cκ hPκ hI hX.walk.sub hX.walk.start).2 (Prod.ext rfl (chart_pre cκ hI hX.emb))
  have e2 : VV k s F n (z, pre P κ y₀) = VV k s F n (z, pre P κ y₂) := by
    rw [VV_pre hk hF cκ hPκ n z hIy, VV_pre hk hF cκ hPκ n z hI2]
    have hF' : Measurable (pull P κ F) := measurable_pull hF
    rw [← VV_dil hk hF' n z hIy hI1 (hd := hδ0) ⟨rfl, rfl, N8_1Fin.ch_bk hcD _ _⟩]
    exact VV_rel hk hF' n z hI1 hI2 rfl (fun _ _ => rfl) hrel.symm
  have e3 : pre P κ y₂ = xin k s (P.join ((a₂.path.map (aff 1 e)).map g)) (g ∘ phi s e a₂ o) (-o) w' m' := by
    have c1 : (y₀.1).map κ = (a₂.path.map (aff 1 e)).map g := by
      have h1 : y₀.1 = a.path := by
        have h2 : a.path.map (fillChart (st0 v).2.2) = a.path :=
          (N17_2Chart.map_congr hX.walk.sub (ch_st0 v)).trans (map_ident a.path)
        show (Curve.const (pt 0)).join (a.path.map (fillChart (st0 v).2.2)) = a.path
        rw [h2, ← hX.walk.start]
        exact N7_3Fin.const_join hX.simple
      rw [h1, ← hY]
      exact (N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hX.walk.sub hE.cont
        hE.maps hg).symm
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show P.join ((y₀.1).map κ) = (P.join ((a₂.path.map (aff 1 e)).map g)).join
        ((Curve.const (pt 0)).map ((g ∘ phi s e a₂ o) ∘ pkc s (-o) m'))
      obtain ⟨xb, Sb, -, -⟩ := ha₂.stop_at (lt_top_iff_ne_top.2 hl₂)
      have hs2 := Sb.walk.sub
      obtain ⟨b1, b2, b3⟩ := N7_3Fin.map_facts hs2 (Emb.aff one_pos e).cont
      have hs3 : (a₂.path.map (aff 1 e)).trace ⊆ closure half := by
        rw [b3]; rintro _ ⟨p, hp, rfl⟩; exact (Emb.aff one_pos e).maps (hs2 hp)
      obtain ⟨c2, c3, -⟩ := N7_3Fin.map_facts hs3 hg
      have h2 : ((g ∘ phi s e a₂ o) ∘ pkc s (-o) m') (pt 0) =
          (P.join ((a₂.path.map (aff 1 e)).map g)).finish := by
        have h3 : P.finish = ((a₂.path.map (aff 1 e)).map g).start := by
          rw [c2, b1, Sb.walk.start, hP, ← realPt_zero, aff_real, zero_add]
        rw [N8_4Fin.finish_join' h3, c3, ← hY, ← q3]
        rfl
      rw [c1, const_map, h2, N8_4Fin.join_const]
    · exact hi'.symm
    · refine bk_congr fun p hp => ?_
      have h1 : ch y₂ p = a.zipChart a.life.toNNReal (dilation d⁻¹ p) :=
        (N8_1Fin.ch_bk hcD _ _ hp).trans (hchy (dil_mem hid hp))
      have h2 := hFG (dil_mem hid hp)
      rw [Function.comp_apply, dil_redo hd.ne'] at h2
      show g (pkc s e m (ch y₂ p)) = g (phi s e a₂ o (pkc s (-o) m' (ch (st0 _) p)))
      rw [h1, ch_st0 _ hp]
      exact congrArg g h2
  show VV k s F n (z, actS (pre P κ (st0 (iw k s w e m))) a) = _
  rw [hi, e1, e2, e3]

end IGBlueprint.Lib.N7_4Fin
