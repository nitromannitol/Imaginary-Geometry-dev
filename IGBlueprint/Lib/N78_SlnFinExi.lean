import IGBlueprint.Lib.N78_SlnFinWal
import IGBlueprint.Lib.N77_5FinFstLenCls

/-!
# Node 78.1, `SecondFromStub`: a good pair has a code

`exists_chart`: the code of the chart of a face. `mid_curve`: a middle piece of a curve and of its packed lift. `exists_cell`: the code of a face,
with its times on `b` and on `a`. `exists_rel`: the code of the pair.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology TopologicalSpace

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq isOpen_Hp)
open IGBlueprint.Lib.N50_2Fin (Khf inK rlK rlK_cont ifK)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex Clk)

local notation "I" => unitInterval

variable {A B S : Curve} {a b : Passage} {τ σ : ℝ} {K : Set ℕ} {L : ℕ → Lens}

/-- The points of the open half-plane under the chart. -/
theorem chart_point {l : Lens} (hv : l.valid) {z : ℂ} (hz : z ∈ H) :
    l.liftMap z ∈ points l.dom ∧ l.chart (pt z) = packed (l.liftMap z) := by
  obtain ⟨y, hy, e⟩ := hv.2.1 ⟨z, hz, rfl⟩
  have h1 : l.liftMap z = y := by
    show unpack (l.chart (pt z)) = y
    rw [← e, N29_5.unpack_packed]
  rw [h1]; exact ⟨hy, e.symm⟩

theorem exists_chart (F : Fam a b K L) (h : Cfg A a b S τ) {E : I ≃ₜ I} (hE : Clo S a τ E) {m : ℕ} (hm : m ∈ K) (hf : Fc S m)
    (hsc : (L m).scaled) : ∃ k : Cht, ChartOK S.rep (planeList m) k ∧ (∀ y : Khf, k.1 y = expPacked ((L m).chart y)) ∧
      ∀ α β, Span (L m) a α β → ∀ x : ℝ, ∃ u : I, k.2.2.1 x = E u ∧ τ * u ∈ Ioo α β := by
  have hl := F.inc m hm
  have hv := hl.1
  have hPts := closure_room_Pts h.tri.ha h.tri.hc hl
  have hfc : ContinuousOn (fun y => expPacked ((L m).chart y)) (closure half) :=
    N53_2Fin.exp_cont.comp hv.2.2.1 fun y hy => hPts (hv.2.2.2.1.mapsTo hy)
  let f : C(Khf, Sph) := ⟨fun y => expPacked ((L m).chart y), hfc.comp_continuous continuous_subtype_val fun y => y.2⟩
  have hval : ∀ z : Hs, f (inK z) = pt ((L m).project z) := fun z => by
    show expPacked ((L m).chart (pt z.1)) = _
    rw [(chart_point hv z.2).2, N34_3.expPacked_packed_gap]; rfl
  have hFc : Continuous fun z : Hs => (L m).project z := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (f.continuous.comp inK.continuous).congr hval
  let G : C(Hs, ℂ) := ⟨fun z => (L m).project z, hFc⟩
  have hGe : ∀ z ∈ H, ext0 G z = (L m).project z := fun z hz => ext0_eq G hz
  have hd : DifferentiableOn ℂ (ext0 G) H := by
    have h1 : DifferentiableOn ℂ (L m).project H := fun z hz =>
      (Complex.differentiable_exp.differentiableAt.comp z (hv.1.2.2.2.2 z ⟨z, hz, rfl⟩ (OnePoint.coe_ne_infty _))).differentiableWithinAt
    exact h1.congr hGe
  have hph : ∀ z : Hs, pt (G z) ∈ phys (L m) := fun z => ⟨_, ⟨_, (chart_point hv z.2).1, rfl⟩, rfl⟩
  have wa : (a.packedLine.between (L m).entry (L m).exit).openTrace ⊆ closure (L m).room := by
    rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hv _
  have wc : ((a.translate 1).packedLine.between (L m).entry (L m).exit).openTrace ⊆ closure (L m).room := by
    rw [hl.2.2.2.2.2]; exact N77_5Second.openTrace_closure hv _
  obtain ⟨α, β, hA⟩ := N77_5Second.exists_span hv h.tri.ha hl.2.2.1
  obtain ⟨γ, δ, hC⟩ := N77_5Second.exists_span hv h.tri.hc hl.2.2.2.1
  obtain ⟨P, p1, p2, p3⟩ := wall_clock hE hv h.tri.ha (fun _ _ => rfl) hA
    (h.wall_le hl hf.2.1 (F.enclosed h hm) a (Or.inl rfl) hA wa) .right hl.2.2.2.2.1
  obtain ⟨Q, q1, q2, -⟩ := wall_clock hE hv h.tri.hc (fun _ hx => ex_translate a hx) hC
    (h.wall_le hl hf.2.1 (F.enclosed h hm) _ (Or.inr rfl) hC wc) .left hl.2.2.2.2.2
  refine ⟨(f, G, P, Q), ⟨hval, hd, fun z z' hne e => hne ?_, fun z t e => ?_, ?_, p1, q1, fun x => ?_, fun x => ?_⟩, fun y => rfl, ?_⟩
  · have hz := chart_point hv z.2
    have hz' := chart_point hv z'.2
    obtain ⟨y, hy, ey⟩ := hl.2.1
    have hg : ∀ {v}, v ∈ points (L m).dom → v ∈ a.gapRegion (a.translate 1) := fun {v} hv => connectedComponentIn_subset _ y (ey ▸ hv)
    have e1 : (L m).liftMap z = (L m).liftMap z' := h.part.2.2.2.1.injOn (hg hz.1) (hg hz'.1) e
    have e2 : (L m).chart (pt z.1) = (L m).chart (pt z'.1) := by rw [hz.2, hz'.2, e1]
    exact Subtype.ext (OnePoint.coe_injective (hv.2.2.2.1.injOn (inK z).2 (inK z').2 e2))
  · exact F.off_S h hm (hph z) (by
      have e : pt (G z) = S.rep t := e
      rw [e]; exact N17_2Chart.rep_mem_trace S t)
  · obtain ⟨z, hz, h1, h2⟩ := hsc
    have h3 : sInf {i | planeList i ∈ (L m).physical} = m :=
      le_antisymm (Nat.sInf_le (F.mem m hm)) (not_lt.1 fun hn => F.min m hm _ hn (Nat.sInf_mem (s := {i | planeList i ∈ (L m).physical}) ⟨m, F.mem m hm⟩))
    simp only [h3] at h2
    exact ⟨⟨z, hz⟩, h1, h2⟩
  · have := p2 x
    rw [show Side.right.sign = 1 from rfl, one_mul] at this
    exact this
  · have := q2 x
    rw [show Side.left.sign = -1 from rfl, neg_one_mul] at this
    exact this
  · intro α' β' hA' x
    have e1 : α = α' := N77_5Second.arc_inj h.tri.ha hA.s0 hA'.s0 (hA.entry.symm.trans hA'.entry)
    have e2 : β = β' := N77_5Second.arc_inj h.tri.ha hA.t1 hA'.t1 (hA.exit.symm.trans hA'.exit)
    rw [← e1, ← e2]; exact p3 x

/-- A monotone change of time carries pieces to pieces. -/
theorem mid_eq {F G : ℝ → Sph} {φ : ℝ → ℝ} (hm : StrictMonoOn φ I) (hc : ContinuousOn φ I) (hG : ContinuousOn G I) (hI : MapsTo φ I I)
    (e : ∀ x ∈ I, F x = G (φ x)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    (Curve.ofFun fun x => F (s + (t - s) * x)) = Curve.ofFun fun x => G (φ s + (φ t - φ s) * x) := by
  have hJ : ∀ x ∈ Icc 0 (t - s), s + x ∈ I := fun x hx => ⟨by linarith [hs.1, hx.1], by linarith [hx.2, ht.2]⟩
  refine N11_1FinFin.upTo_clock (F := fun x => F (s + x)) (G := fun x => G (φ s + x))
    (φ := fun x => φ (s + x) - φ s) (sub_nonneg.2 hst) (by simp) (by simp) ?_ ?_ ?_ fun x hx => ?_
  · intro x hx y hy hxy
    exact sub_le_sub_right (hm.monotoneOn (hJ x hx) (hJ y hy) (by linarith)) _
  · exact (hc.comp (by fun_prop) hJ).sub continuousOn_const
  · refine hG.comp (by fun_prop) fun x hx => ?_
    exact ⟨by linarith [(hI hs).1, hx.1], by linarith [hx.2, (hI ht).2]⟩
  · simp only [add_sub_cancel]
    exact e _ (hJ x hx)

theorem mid_curve {φ ψ ω : ℝ → ℝ} (hc : Clk B b φ ψ) (P : N29_5Fin.Par b.packedLine (fun t => pt (lineArc b.pos t)) ω) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : B.part (φ s) (φ t) = (b.packedLine.part (ω s) (ω t)).map expPacked := by
  have hω := P.mem s hs
  have hω' := P.mem t ht
  have hJ : ∀ x ∈ Icc (0 : ℝ) 1, ω s + (ω t - ω s) * x ∈ I := fun x hx => by
    constructor <;> nlinarith [hω.1, hω.2, hω'.1, hω'.2, hx.1, hx.2]
  have hrun : ContinuousOn b.packedLine.run I := (N17_2Window.continuous_run _).continuousOn
  have hP : MapsTo b.packedLine.run I N53_2Fin.Pts := fun x hx => by
    obtain ⟨t, ht, rfl⟩ := P.surj x hx
    rw [P.run t ht]; exact arc_Pts b ht
  have hexp : ContinuousOn (fun x => expPacked (b.packedLine.run x)) I := N53_2Fin.exp_cont.comp hrun hP
  have h1 := mid_eq (F := ex b) (G := B.run) hc.mono hc.cφ (N17_2Window.continuous_run B).continuousOn
    hc.mφ (fun x hx => (hc.run x hx).symm) hs ht hst
  have h2 := mid_eq (F := ex b) (G := fun x => expPacked (b.packedLine.run x)) P.mono (par_cont P) hexp
    P.mem (fun x hx => by show _ = expPacked _; rw [P.run x hx]) hs ht hst
  rw [Curve.part, Curve.part, N62_7Fin.map_ofFun (F := fun x => b.packedLine.run (ω s + (ω t - ω s) * x)) (hrun.comp (by fun_prop) hJ)
    (hexp.comp (by fun_prop) hJ), ← h1, h2]

/-- The code of a face. -/
theorem exists_cell (F : Fam a b K L) (h : Cfg A a b S τ) (G : Sig S b K L σ) {φ ψ : ℝ → ℝ} (hc : Clk B b φ ψ) {E : I ≃ₜ I}
    (hE : Clo S a τ E) {X : ℕ → ℕ → I} (hX : OnceOK S.rep X) {m : ℕ} (hm : m ∈ K) (hf : Fc S m) (hsc : (L m).scaled) :
    ∃ e : Cell, CellOK S B ((L m).traversal b.packedLine) (planeList m) X (φ σ) e ∧
      (∀ s t, Span (L m) b s t → e.2.2.1 = φ s ∧ e.2.2.2 = φ t) ∧
      ∀ α β, Span (L m) a α β → ∀ x : ℝ, ∃ u : I, e.1.2.2.1 x = E u ∧ τ * u ∈ Ioo α β := by
  obtain ⟨k, hk, hk1, hk2⟩ := exists_chart F h hE hm hf hsc
  obtain ⟨s, t, hs⟩ := F.span h hm
  have hv := (F.inc m hm).1
  have hσ : σ ∈ I := ⟨G.s0, G.s1.le⟩
  have hK := N77_5FinFst.Len.cpt_room (L m)
  set Y := b.packedLine.between (L m).entry (L m).exit with hY
  have hYs : Y.trace ⊆ closure (L m).room := by
    rw [hY, (F.cross h hm).2.1]; exact inter_subset_right
  have hZ : (L m).traversal b.packedLine = Y.map (N77_5FinFst.Len.inv (L m)) := rfl
  have hZs : ((L m).traversal b.packedLine).trace ⊆ closure half := by
    rw [hZ, N6_4Fin.trace_map_on hK hYs (N77_5FinFst.Len.inv_cont hv)]
    rintro _ ⟨y, hy, rfl⟩
    exact (N77_5FinFst.Len.inv_spec hv (hYs hy)).1
  set Z := (L m).traversal b.packedLine with hZd
  let r : C(I, Khf) := ⟨fun u => ⟨Z.rep u, hZs (N17_2Chart.rep_mem_trace Z u)⟩, Z.rep.continuous.subtype_mk _⟩
  have hr : Curve.ofRaw (push incl r) = Z := by
    have : push incl r = Z.rep := ContinuousMap.ext fun u => rfl
    rw [this, N17_2Chart.ofRaw_rep]
  refine ⟨(k, r, φ s, φ t), ⟨hX, hk, (hc.mφ hs.s0).1, hc.mono hs.s0 hs.t1 hs.lt, hc.mono.monotoneOn hs.t1 hσ (G.inn m hm hf s t hs), hr, ?_⟩, ?_, hk2⟩
  · show Curve.ofRaw (push k.1 r) = B.part (φ s) (φ t)
    obtain ⟨ω, P⟩ := N29_5Fin.packed_par (pl h.tri.hb)
    have hft : ∀ {u : ℝ}, u ∈ I → b.packedLine.firstTime {pt (lineArc b.pos u)} = ω u := fun {u} hu => by
      rw [← P.run u hu]; exact N29_5Fin.firstTime_run P.simple (P.mem u hu)
    have hYp : Y = b.packedLine.part (ω s) (ω t) := by
      rw [hY, Curve.between, hs.entry, hs.exit, hft hs.s0, hft hs.t1]
    rw [mid_curve hc P hs.s0 hs.t1 hs.lt.le, ← hYp, push_map, hr, hZ,
      N17_2Chart.map_map hK isClosed_closure.isCompact hYs (N77_5FinFst.Len.inv_cont hv)
        (fun y hy => (N77_5FinFst.Len.inv_spec hv hy).1) (sm_cont k.1)]
    refine N17_2Chart.ofFun_congr fun u => ?_
    have hu : Y.run u ∈ closure (L m).room := hYs ⟨u, u.2, rfl⟩
    have h1 := N77_5FinFst.Len.inv_spec hv hu
    show sm k.1 (N77_5FinFst.Len.inv (L m) (Y.run u)) = expPacked (Y.run u)
    rw [show sm k.1 (N77_5FinFst.Len.inv (L m) (Y.run u)) = k.1 ⟨_, h1.1⟩ from sm_eq k.1 ⟨_, h1.1⟩, hk1]
    show expPacked ((L m).chart (N77_5FinFst.Len.inv (L m) (Y.run u))) = _
    rw [h1.2]
  · intro s' t' hs'
    have e1 : s = s' := N77_5Second.arc_inj h.tri.hb hs.s0 hs'.s0 (hs.entry.symm.trans hs'.entry)
    have e2 : t = t' := N77_5Second.arc_inj h.tri.hb hs.t1 hs'.t1 (hs.exit.symm.trans hs'.exit)
    rw [← e1, ← e2]; exact ⟨rfl, rfl⟩

instance : Nonempty Cell :=
  ⟨((ContinuousMap.const _ pole, ContinuousMap.const _ 0, ContinuousMap.const _ 0, ContinuousMap.const _ 0), ContinuousMap.const _ ifK, 0, 0)⟩

/-- The codes of all faces, with the order of the clocks. -/
theorem exists_cells (F : Fam a b K L) (h : Cfg A a b S τ) (G : Sig S b K L σ) {φ ψ : ℝ → ℝ} (hc : Clk B b φ ψ)
    (hS : S = N11_1FinFin.upTo (ex a) τ) (hFK : ∀ m, Fc S m → m ∈ K) (hsc : ∀ m ∈ K, (L m).scaled) :
    ∃ (e : ℕ → Cell) (X : ℕ → ℕ → I), ∀ m, Fc S m → CellOK S B ((L m).traversal b.packedLine) (planeList m) X (φ σ) (e m) ∧
      (∀ s t, Span (L m) b s t → (e m).2.2.1 = φ s ∧ (e m).2.2.2 = φ t) ∧
      ∀ j, Fc S j → ∀ α β α' β', Span (L m) a α β → Span (L j) a α' β' → β ≤ α' → ∀ x y : ℝ, (e m).1.2.2.1 x ≤ (e j).1.2.2.1 y := by
  by_cases hne : ∃ m, Fc S m
  swap
  · exact ⟨fun _ => Classical.arbitrary _, fun _ _ => 0, fun m hm => absurd ⟨m, hm⟩ hne⟩
  have h0 : 0 < τ := by
    obtain ⟨m, hf⟩ := hne
    have hl := F.inc m (hFK m hf)
    obtain ⟨α, β, hA⟩ := N77_5Second.exists_span hl.1 h.tri.ha hl.2.2.1
    refine (hA.s0.1.trans_lt hA.lt).trans_le (h.wall_le hl hf.2.1 (F.enclosed h (hFK m hf)) a (Or.inl rfl) hA ?_)
    rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _
  obtain ⟨E, hE⟩ := exists_clo h hS h0
  obtain ⟨X, hX⟩ := exists_once h hE
  choose! e e1 e2 e3 using fun m (hf : Fc S m) => exists_cell F h G hc hE hX (hFK m hf) hf (hsc m (hFK m hf))
  refine ⟨e, X, fun m hm => ⟨e1 m hm, e2 m hm, fun j hj α β α' β' hA hA' hb x y => ?_⟩⟩
  obtain ⟨u, hu, hu'⟩ := e3 m hm α β hA x
  obtain ⟨v, hv, hv'⟩ := e3 j hj α' β' hA' y
  rw [hu, hv]
  refine hE.mono.monotone (show (u : ℝ) ≤ v from ?_)
  exact (lt_of_mul_lt_mul_left ((hu'.2.trans_le hb).trans hv'.1) h0.le).le

/-- **A good pair has a code.** -/
theorem exists_rel (F : Fam a b K L) (h : Cfg A a b S τ) (G : Sig S b K L σ) {φ ψ : ℝ → ℝ} (hc : Clk B b φ ψ)
    (hS : S = N11_1FinFin.upTo (ex a) τ) (hFK : ∀ m, Fc S m → m ∈ K) (hsc : ∀ m ∈ K, (L m).scaled) {ζ : ℕ → Curve}
    (hζ : ∀ m, Fc S m → ζ m = (L m).traversal b.packedLine) : ∃ c, Rel c ((S, B.part (φ σ) 1), ζ) B := by
  obtain ⟨e, X, he⟩ := exists_cells F h G hc hS hFK hsc
  have hσ : σ ∈ I := ⟨G.s0, G.s1.le⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  refine ⟨(e, X, φ σ), ⟨(hc.mφ hσ).1, ?_, rfl, fun m hm => ?_, fun m j hm hj hne => ?_, fun q q' h0 hq hq' => ?_⟩⟩
  · show φ σ < 1
    rw [← hc.one]; exact hc.mono hσ h1 G.s1
  · show CellOK S B (ζ m) (planeList m) X (φ σ) (e m)
    rw [hζ m hm]; exact (he m hm).1
  · have hlm := F.inc m (hFK m hm)
    have hlj := F.inc j (hFK j hj)
    obtain ⟨α, β, Am⟩ := N77_5Second.exists_span hlm.1 h.tri.ha hlm.2.2.1
    obtain ⟨α', β', Aj⟩ := N77_5Second.exists_span hlj.1 h.tri.ha hlj.2.2.1
    obtain ⟨s, t, Sm⟩ := F.span h (hFK m hm)
    obtain ⟨s', t', Sj⟩ := F.span h (hFK j hj)
    have hd : points (L m).dom ≠ points (L j).dom := by
      intro e
      have e' : (L m).physical = (L j).physical := by rw [Lens.physical, Lens.physical, e]
      rcases lt_trichotomy m j with c | c | c
      · exact F.min j (hFK j hj) m c (e' ▸ F.mem m (hFK m hm))
      · exact hne c
      · exact F.min m (hFK m hm) j c (e' ▸ F.mem j (hFK j hj))
    have wa : ∀ {l : Lens}, l.incident a (a.translate 1) →
        (a.packedLine.between l.entry l.exit).openTrace ⊆ closure l.room := fun {l} hl => by
      rw [hl.2.2.2.2.1]; exact N77_5Second.openTrace_closure hl.1 _
    rcases N77_5Second.wall_disjoint h.tri h.ab hlm hlj hd a (Or.inl rfl) Am Aj (wa hlm) (wa hlj)
      (F.cross h (hFK m hm)) (F.cross h (hFK j hj)) with h2 | h2
    · refine Or.inl ⟨(he m hm).2.2 j hj α β α' β' Am Aj h2, ?_⟩
      show (e m).2.2.2 ≤ (e j).2.2.1
      rw [((he m hm).2.1 s t Sm).2, ((he j hj).2.1 s' t' Sj).1]
      exact hc.mono.monotoneOn Sm.t1 Sj.s0 ((N77_5Second.precedes_span h.tri.hb Sm Sj).1
        (h.part.2.2.2.2.2.2 _ _ hlm hlj ((N77_5Second.precedes_span h.tri.ha Am Aj).2 h2)).2)
    · refine Or.inr ⟨(he j hj).2.2 m hm α' β' α β Aj Am h2, ?_⟩
      show (e j).2.2.2 ≤ (e m).2.2.1
      rw [((he j hj).2.1 s' t' Sj).2, ((he m hm).2.1 s t Sm).1]
      exact hc.mono.monotoneOn Sj.t1 Sm.s0 ((N77_5Second.precedes_span h.tri.hb Sj Sm).1
        (h.part.2.2.2.2.2.2 _ _ hlj hlm ((N77_5Second.precedes_span h.tri.ha Aj Am).2 h2)).2)
  · have hq' : (q' : ℝ) ≤ φ σ := hq'
    have hqI' : (q' : ℝ) ∈ I := ⟨h0.trans hq.le, hq'.trans (hc.mφ hσ).2⟩
    have hqI : (q : ℝ) ∈ I := ⟨h0, hq.le.trans hqI'.2⟩
    have h2 : ψ q < ψ q' := by rw [← hc.mono.lt_iff_lt (hc.mψ hqI) (hc.mψ hqI'), hc.φψ _ hqI, hc.φψ _ hqI']; exact hq
    have h3 : ψ q' ≤ σ := by rw [← hc.mono.le_iff_le (hc.mψ hqI') hσ, hc.φψ _ hqI']; exact hq'
    obtain ⟨x, hx, hxI, m, hm, -, hs⟩ := F.dense h (hc.mψ hqI).1 h2 (hc.mψ hqI').2
    have hxI' := Ioo_subset_Icc_self hxI
    obtain ⟨s, t, hst⟩ := F.span h hm
    have hxs := hs s t hst
    have hf : Fc S m := by
      by_contra hn
      linarith [G.out m hm hn s t hst, hxs.1, hx.2]
    refine ⟨m, hf, ?_, ?_⟩
    · show (q : ℝ) < (e m).2.2.2
      rw [((he m hf).2.1 s t hst).2, ← hc.φψ _ hqI]
      exact hc.mono (hc.mψ hqI) hst.t1 (hx.1.trans hxs.2)
    · show (e m).2.2.1 < (q' : ℝ)
      rw [((he m hf).2.1 s t hst).1, ← hc.φψ _ hqI']
      exact hc.mono hst.s0 (hc.mψ hqI') (hxs.1.trans hx.2)

end IGBlueprint.Lib.N78_SlnFin
