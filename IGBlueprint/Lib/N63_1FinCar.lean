import IGBlueprint.Lib.N63_1FinThr
import IGBlueprint.Lib.N63_1FinCor
import IGBlueprint.Lib.N63_1FinRcv

/-!
# Node 63.1: a good stage through its contacts

`arc_thr`: the translate of the path of a good stage whose interior stretches are pieces of rays follows one ray through each contact in a cap.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N28_2Fin (Fol)
open IGBlueprint.Lib.N28_4Fin (Ridge CR crv)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads StageGoodD Carried rim_nhds value_cont F_eq)

theorem trl_inj (P : ℝ) : Function.Injective (translate (P : ℂ)) := by
  intro p q h
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd h.symm (OnePoint.coe_ne_infty (w + (P : ℂ)))
  | coe v =>
    induction q using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty (v + (P : ℂ)))
    | coe w => exact congrArg pt (add_right_cancel (OnePoint.coe_injective (show pt (v + P) = pt (w + P) from h)))

theorem trl_cont (P : ℝ) : Continuous (translate (P : ℂ)) := N34_5Fin.continuous_translate' _

theorem trl_up (P : ℝ) {p : Sph} (h : p ∈ half) : translate (P : ℂ) p ∈ half := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w + (P : ℂ), show 0 < (w + (P : ℂ)).im by rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw, rfl⟩

/-- Near a point of the base: in the rim, and interior or in the base. -/
theorem near_base {D : Receiver} (h0 : 0 < D.radius) {x : ℝ} (hx : x ∈ D.base) :
    ∀ᶠ p in 𝓝 (realPt x), p ∈ closure half → p ∈ D.rim ∧ (p ∈ half ∨ p ∈ realPt '' D.base) := by
  have h1 : ∀ᶠ p in 𝓝 (realPt x), p ∈ pt '' {z : ℂ | z.re ∈ D.base} := by
    refine (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)).mem_nhds ⟨(x : ℂ), ?_, rfl⟩
    show ((x : ℂ)).re ∈ D.base
    rw [Complex.ofReal_re]; exact hx
  filter_upwards [h1, rim_nhds h0 hx] with p hp hr hcl
  refine ⟨hr hcl, ?_⟩
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨z', e, hi, -⟩ := rim_eq (hr hcl)
  have e := OnePoint.coe_injective e
  subst e
  rcases hi.eq_or_lt with h | h
  · exact Or.inr ⟨z.re, hz, congrArg pt (Complex.ext (by simp) (by simp [← h]))⟩
  · exact Or.inl ⟨z, h, rfl⟩

variable {ι : Type} {y : ι → ℝ → ℂ} {z : ι → ℂ}

/-- **A good stage through its contacts.** -/
theorem arc_thr {k : ℝ} (hk : flowing k) {S : Set Sample} (hRg : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) {w : Word} {X : Stage} {g : HField}
    (G : StageGoodD k S w X g) {h : PlaneField} {θ : ℝ} {b : ι → Passage} {a : Passage}
    (hb : ∀ i, (b i).pos = y i ∧ (b i).I = univ ∧ (b i).offset = -θ * chi k) (hP : ∀ i, PairOk k S (U := ⊤) h a (b i))
    (hR : ∀ i, Ridge (y i) (z i)) (hr : ∀ i i' a b, y i a = y i' b → CR (y i) (y i') a b) {D : Receiver} {q : ℝ} (hq : -2 < q)
    (hm : D.meets a w q) (htr : D.transports (U := ⊤) k θ h ⟨w, 0, g, X⟩) {P : ℝ} {Ψ : SphereMap} (hF : D.F = Ψ ∘ translate (P : ℂ)) {A : Curve}
    (hA : A = X.path.map (translate (P : ℂ))) (hC : Cvd A Ψ fun i => crv (y i) (z i)) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ∈ D.base)
    (hTx : A.run T = realPt (x + P)) : ∃ i, A.throughVisit T Ψ (crv (y i) (z i)) := by
  set c := X.path with hc
  have h0 : 0 < D.radius := hm.1
  have hcc : Continuous c.run := N17_2Window.continuous_run c
  -- the clock of the arc
  obtain ⟨φ, hφ⟩ : ∃ φ, Clocked A (translate (P : ℂ) ∘ c.run) φ := by
    rw [hA]; exact clocked_fun ((trl_cont P).comp hcc).continuousOn
  have hinj : InjOn c.run (Ico 0 1) := G.inj
  have hmv : Mvs (translate (P : ℂ) ∘ c.run) := fun u hu v hv huv =>
    ⟨(u + v) / 2, ⟨by linarith, by linarith⟩, fun e => by
      have := hinj ⟨by linarith [hu.1], by linarith [hv.2]⟩ ⟨hu.1, by linarith [hv.2]⟩ (trl_inj P e)
      linarith⟩
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := clk_inv hφ hmv
  have hφc := clk_cont hφ
  have hφs := clk_strict hφ hmv
  have p6 : ∀ v ∈ unitInterval, ψ (φ v) = v := fun v hv => hφs.injOn (p3 (hφ.maps hv)) hv (p5 _ (hφ.maps hv))
  have hio : ∀ {t}, t ∈ Ioo (0 : ℝ) 1 → ψ t ∈ Ioo (0 : ℝ) 1 := fun {t} ht => by
    have ht' : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    exact ⟨(p3 ⟨le_rfl, zero_le_one⟩).1.trans_lt (p2 ⟨le_rfl, zero_le_one⟩ ht' ht.1), (p2 ht' ⟨zero_le_one, le_rfl⟩ ht.2).trans_le (p3 ⟨zero_le_one, le_rfl⟩).2⟩
  have hTI : T ∈ unitInterval := ⟨hT.1.le, hT.2.le⟩
  have hcT : c.run (ψ T) = realPt x := trl_inj P (by
    rw [N7_3Fin.translate_realPt, ← hTx]; exact (p4 T hTI).symm)
  -- the stretch in the cap
  have hψT : ContinuousAt ψ T := p1.continuousAt (Icc_mem_nhds hT.1 hT.2)
  have hnear : ∀ᶠ t in 𝓝 T, t ∈ Ioo (0 : ℝ) 1 ∧ c.run (ψ t) ∈ D.rim ∧ (c.run (ψ t) ∈ half ∨ c.run (ψ t) ∈ realPt '' D.base) := by
    have h1 : Tendsto (fun t => c.run (ψ t)) (𝓝 T) (𝓝 (realPt x)) := by rw [← hcT]; exact (hcc.tendsto _).comp hψT.tendsto
    filter_upwards [h1.eventually (near_base h0 hx), Ioo_mem_nhds hT.1 hT.2] with t h2 h3
    exact ⟨h3, h2 (G.upper ⟨ψ t, p3 ⟨h3.1.le, h3.2.le⟩, rfl⟩)⟩
  obtain ⟨ε, hε, HB⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  rw [Real.ball_eq_Ioo] at HB
  set p := T - ε / 2 with hp
  set r := T + ε / 2 with hrd
  have hsub : ∀ t ∈ Icc p r, t ∈ Ioo (0 : ℝ) 1 ∧ c.run (ψ t) ∈ D.rim ∧ (c.run (ψ t) ∈ half ∨ c.run (ψ t) ∈ realPt '' D.base) :=
    fun t ht => HB t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI : ∀ t ∈ Icc p r, t ∈ unitInterval := fun t ht => ⟨(hsub t ht).1.1.le, (hsub t ht).1.2.le⟩
  have hTp : T ∈ Ioo p r := ⟨by linarith, by linarith⟩
  have hAF : ∀ t ∈ Icc p r, Ψ (A.run t) = D.F (c.run (ψ t)) := fun t ht => by rw [hF, p4 t (hI t ht)]; rfl
  set gg : ℝ → ℂ := fun t => value (D.F (c.run (ψ t))) with hgg
  have hgp : ∀ t ∈ Icc p r, D.F (c.run (ψ t)) = pt (gg t) := fun t ht => F_eq htr.1 (hsub t ht).2.1
  have hgc : ContinuousOn gg (Icc p r) := value_cont (α := fun t => c.run (ψ t)) htr.1 hm.2.2.1
    (hcc.comp_continuousOn (p1.mono hI)) fun t ht => (hsub t ht).2.1
  have hgi : InjOn gg (Icc p r) := fun t ht t' ht' e => by
    have h1 : D.F (c.run (ψ t)) = D.F (c.run (ψ t')) := by rw [hgp t ht, hgp t' ht', e]
    have h2 := hm.2.2.2.1 (hsub t ht).2.1 (hsub t' ht').2.1 h1
    have h3 := hio (hsub t ht).1
    have h4 := hio (hsub t' ht').1
    exact p2.injOn (hI t ht) (hI t' ht') (hinj ⟨h3.1.le, h3.2⟩ ⟨h4.1.le, h4.2⟩ h2)
  have hup : ∀ t ∈ Icc p r, c.run (ψ t) ∈ half → A.run t ∈ half := fun t ht h => by rw [p4 t (hI t ht)]; exact trl_up P h
  have mp : p ∈ Icc p r := ⟨le_rfl, by linarith⟩
  refine thr_of hR hr hC (g := gg) (p := p) (r := r) (hsub p mp).1.1.le (hsub r ⟨by linarith, le_rfl⟩).1.2.le
    (fun t ht => (hAF t ht).trans (hgp t ht)) hgc hgi hTp ?_ fun t ht => ?_
  · -- an interior time before the visit
    obtain ⟨v, hv, hvh⟩ := G.leaves (ψ p) (ψ T) (hio (hsub p mp).1).1.le (p2 (hI p mp) hTI (by linarith)) (hio hT).2
    have hvI : v ∈ unitInterval := ⟨(hio (hsub p mp).1).1.le.trans hv.1.le, hv.2.le.trans (hio hT).2.le⟩
    have h1 : φ v ∈ Ioo p T := ⟨by rw [← p5 p (hI p mp)]; exact hφs (p3 (hI p mp)) hvI hv.1, by rw [← p5 T hTI]; exact hφs hvI (p3 hTI) hv.2⟩
    exact ⟨φ v, h1, hup _ ⟨h1.1.le, by linarith [h1.2]⟩ (by rw [p6 v hvI]; exact hvh)⟩
  · have htI : t ∈ Icc p r := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨h01, -, h2 | h2⟩ := hsub t htI
    · exact Or.inl (hup t htI h2)
    · refine Or.inr fun i q' σ hq' hqt hσ => ?_
      obtain ⟨b1, b2, b3⟩ := hb i
      have mq : q' ∈ Icc p r := ⟨hq', by linarith [ht.2]⟩
      have hφm : ∀ x ∈ Icc (ψ q') (ψ t), x ∈ unitInterval ∧ φ x ∈ Icc q' t := fun x hx => by
        have hx' : x ∈ unitInterval := ⟨(p3 (hI q' mq)).1.trans hx.1, hx.2.trans (p3 (hI t htI)).2⟩
        exact ⟨hx', by rw [← p5 q' (hI q' mq)]; exact hφ.mono (p3 (hI q' mq)) hx' hx.1, by rw [← p5 t (hI t htI)]; exact hφ.mono hx' (p3 (hI t htI)) hx.2⟩
      have hin : Carried D X.path (b i) (ψ q') (ψ t) (σ ∘ φ) := by
        refine ⟨hσ.cont.comp (hφc.mono fun x hx => (hφm x hx).1) fun x hx => (hφm x hx).2, fun x hx x' hx' hxx =>
          hσ.mono (hφm x hx).2 (hφm x' hx').2 (hφs (hφm x hx).1 (hφm x' hx').1 hxx), fun x hx => ?_⟩
        obtain ⟨m1, m2⟩ := hφm x hx
        have m3 : φ x ∈ Icc p r := ⟨hq'.trans m2.1, m2.2.trans ht.2.le⟩
        have e1 : c.run x = c.run (ψ (φ x)) := by rw [p6 x m1]
        refine ⟨?_, b2 ▸ mem_univ _, ?_⟩
        · show c.run x ∈ _
          rw [e1]; exact (hsub _ m3).2.1
        · show D.F (c.run x) = _
          rw [e1, hgp _ m3, b1, Function.comp_apply, hσ.pos _ m2]
      obtain ⟨r', hr', τ, e, hτ⟩ := contact hk hRg hRd G (hP i) b3 hq hm htr (hio h01) h2
        ⟨(p3 (hI q' mq)).1, p2 (hI q' mq) (hI t htI) hqt⟩ hin
      have hr'I : r' ∈ unitInterval := ⟨(hio h01).1.le.trans hr'.1.le, hr'.2.le⟩
      have hψm : ∀ x ∈ Icc t (φ r'), x ∈ unitInterval ∧ ψ x ∈ Icc (ψ t) r' := fun x hx => by
        have hx' : x ∈ unitInterval := ⟨(hI t htI).1.trans hx.1, hx.2.trans (hφ.maps hr'I).2⟩
        exact ⟨hx', p2.monotoneOn (hI t htI) hx' hx.1, by rw [← p6 r' hr'I]; exact p2.monotoneOn hx' (hφ.maps hr'I) hx.2⟩
      refine ⟨φ r', by rw [← p5 t (hI t htI)]; exact hφs (p3 (hI t htI)) hr'I hr'.1, τ ∘ ψ, ?_, hτ.cont.comp (p1.mono fun x hx => (hψm x hx).1)
        fun x hx => (hψm x hx).2, fun x hx x' hx' hxx => hτ.mono (hψm x hx).2 (hψm x' hx').2 (p2 (hψm x hx).1 (hψm x' hx').1 hxx), fun x hx => ?_⟩
      · show τ (ψ t) = σ t
        rw [e, Function.comp_apply, p5 t (hI t htI)]
      · obtain ⟨-, -, m3⟩ := hτ.mem _ (hψm x hx).2
        show y i (τ (ψ x)) = value (D.F (X.path.run (ψ x)))
        rw [m3, b1]; rfl

end IGBlueprint.Lib.N63_1Fin
