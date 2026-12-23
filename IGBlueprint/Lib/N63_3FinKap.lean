import IGBlueprint.Lib.N63_1FinCar

/-!
# Node 63.3: a cap whose bank is a piece of a ray

`kap`: a map `F` of the closed half-plane which is injective in the open one and which maps the line near `y₀` to a ray with a strictly monotone clock
gives a cap at `y₀`. The wall may be a wall of a disk or a bank of a slit. `kap_thr`: a good stage goes through a contact in such a cap along one ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N28_4Fin (Ridge CR crv)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads StageGoodD real_mem_rim F_eq value_cont map_arc)
open IGBlueprint.Lib.N63_1Fin (rim_eq PairOk Cvd arc_thr)

/-- The map `F` near the point `y₀` of the line: the wall is the passage `a`, which runs in the direction `e`. -/
structure Nwl (F : SphereMap) (y₀ : ℝ) (e : Side) (a : Passage) (ρ : ℝ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  cont : ContinuousOn ρ (Ioo (y₀ - δ) (y₀ + δ))
  mono : StrictMonoOn (fun y => e.sign * ρ y) (Ioo (y₀ - δ) (y₀ + δ))
  wall : ∀ y ∈ Ioo (y₀ - δ) (y₀ + δ), F (realPt y) = pt (a.pos (ρ y))
  off : ∀ p ∈ half, ∀ y ∈ Ioo (y₀ - δ) (y₀ + δ), F p ≠ F (realPt y)

variable {F : SphereMap} {y₀ δ : ℝ} {e : Side} {a : Passage} {ρ : ℝ → ℝ}

/-- **The cap.** -/
theorem kap (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hfin : MapsTo F half (onSphere ⊤)) (hI : a.I = univ)
    (hl : ∀ t, LocArc a.pos t) (h : Nwl F y₀ e a ρ δ) (arg : ℂ → ℝ) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → let d : Receiver := ⟨y₀, r, e, F, arg⟩
      ContinuousOn d.F d.rim ∧ InjOn d.F d.rim ∧ MapsTo d.F d.rim (onSphere ⊤) ∧
        ∃ u ∈ a.I, ∃ v ∈ a.I, u < v ∧ Icc u v ⊆ a.I ∧ InjOn a.pos (Icc u v) ∧ d.bankArc = a.piece u v := by
  have m0 : y₀ ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith [h.pos], by linarith [h.pos]⟩
  obtain ⟨η, hη, hac, hai⟩ := hl (ρ y₀)
  have hTc : ContinuousAt ρ y₀ := h.cont.continuousAt (Ioo_mem_nhds m0.1 m0.2)
  obtain ⟨r₃, hr₃, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hTc.eventually (Icc_mem_nhds (show ρ y₀ - η < ρ y₀ by linarith)
    (show ρ y₀ < ρ y₀ + η by linarith)))
  refine ⟨min (δ / 2) (r₃ / 2), lt_min (half_pos h.pos) (half_pos hr₃), fun r h0 hle => ?_⟩
  have hle2 : r < δ := by have := hle.trans (min_le_left _ _); linarith [h.pos]
  have hle3 : r < r₃ := by have := hle.trans (min_le_right _ _); linarith
  intro d
  have hcl : d.rim ⊆ closure half := fun p hp => by
    obtain ⟨z, rfl, hz, -⟩ := rim_eq hp; exact N4_5.pt_mem_closure_half hz
  have hb1 : ∀ {y : ℝ}, |y - y₀| ≤ r → y ∈ Ioo (y₀ - δ) (y₀ + δ) := fun {y} hy => by
    have := abs_le.1 hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hb0 : ∀ {y : ℝ}, |y - y₀| ≤ r → y ∈ ball y₀ r₃ := fun {y} hy => by rw [mem_ball, Real.dist_eq]; exact hy.trans_lt hle3
  -- the points of the rim
  have hcase : ∀ p ∈ d.rim, p ∈ half ∨ ∃ y : ℝ, |y - y₀| ≤ r ∧ p = realPt y := fun p hp => by
    obtain ⟨z, rfl, hz, hz'⟩ := rim_eq hp
    rcases hz.eq_or_lt with h | h
    · right
      have hz2 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      exact ⟨z.re, N63_1Fin.re_mem (mem_closedBall_iff_norm.2 hz'), congrArg pt hz2⟩
    · exact Or.inl ⟨z, h, rfl⟩
  have hF1 : ContinuousOn d.F d.rim := hF.mono hcl
  have hF3 : MapsTo d.F d.rim (onSphere ⊤) := fun p hp => by
    rcases hcase p hp with h1 | ⟨y, hy, rfl⟩
    · exact hfin h1
    · exact ⟨_, mem_univ _, (h.wall y (hb1 hy)).symm⟩
  have hF2 : InjOn d.F d.rim := by
    intro p hp q hq hpq
    have hpq : F p = F q := hpq
    rcases hcase p hp with h1 | ⟨y, hy, rfl⟩ <;> rcases hcase q hq with h' | ⟨y', hy', rfl⟩
    · exact hi h1 h' hpq
    · exact absurd hpq (h.off p h1 y' (hb1 hy'))
    · exact absurd hpq.symm (h.off q h' y (hb1 hy))
    · rw [h.wall y (hb1 hy), h.wall y' (hb1 hy')] at hpq
      have h4 := hai (h3 y (hb0 hy)) (h3 y' (hb0 hy')) (OnePoint.coe_injective hpq)
      rw [h.mono.injOn (hb1 hy) (hb1 hy') (show e.sign * _ = e.sign * _ by rw [h4])]
  refine ⟨hF1, hF2, hF3, ?_⟩
  -- the bank
  set f : ℝ → Sph := fun y => realPt (y₀ + e.sign * y) with hf
  have hfc : Continuous f := OnePoint.continuous_coe.comp (by fun_prop)
  have hsy : ∀ y ∈ Icc (-r) r, |e.sign * y| ≤ r := fun y hy => by
    rw [abs_mul, show |e.sign| = 1 by cases e <;> simp [Side.sign], one_mul]; exact abs_le.2 hy
  have hsy' : ∀ y ∈ Icc (-r) r, |y₀ + e.sign * y - y₀| ≤ r := fun y hy => by rw [add_sub_cancel_left]; exact hsy y hy
  have hfm : MapsTo f (Icc (-r) r) d.rim := fun y hy => by
    have h4 := abs_le.1 (hsy y hy)
    exact real_mem_rim (show y₀ + e.sign * y ∈ Icc (y₀ - r) (y₀ + r) from ⟨by linarith [h4.1], by linarith [h4.2]⟩) h0
  set α : ℝ → ℂ := fun y => value (d.F (f y)) with hα
  have hαc : ContinuousOn α (Icc (-r) r) := value_cont hF3 hF1 hfc.continuousOn hfm
  have h1 : d.bankArc = N28_2Fin.arc α (-r) r := by
    have hl : linePiece (d.center - d.s.sign * r) (d.center + d.s.sign * r) = Curve.ofFun fun t => f (-r + (r - -r) * t) := by
      refine N1_2.ofFun_congr fun t _ => ?_
      rw [hf]; dsimp only; congr 1; ring
    have hs : ∀ t ∈ unitInterval, -r + (r - -r) * t ∈ Icc (-r) r := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hq : Continuous fun t => f (-r + (r - -r) * t) := hfc.comp (by fun_prop)
    show (linePiece (d.center - d.s.sign * r) (d.center + d.s.sign * r)).map d.F = _
    rw [hl, map_arc hF3 hF1 hq.continuousOn fun t ht => hfm (hs t ht)]
    rfl
  set τ : ℝ → ℝ := fun y => ρ (y₀ + e.sign * y) with hτ
  have hρc : ContinuousOn τ (Icc (-r) r) := h.cont.comp (by fun_prop) fun y hy => hb1 (hsy' y hy)
  have hρm : StrictMonoOn τ (Icc (-r) r) := by
    intro y hy y' hy' hyy
    have m2 := hb1 (hsy' y hy)
    have m2' := hb1 (hsy' y' hy')
    show ρ (y₀ + e.sign * y) < ρ (y₀ + e.sign * y')
    cases e with
    | left =>
      have h4 := h.mono m2' m2 (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at h4 ⊢; linarith
    | right =>
      have h4 := h.mono m2 m2' (by simp only [Side.sign]; linarith)
      simp only [Side.sign] at h4 ⊢; linarith
  have m1 : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have m2 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hsub : Icc (τ (-r)) (τ r) ⊆ Icc (ρ y₀ - η) (ρ y₀ + η) := Icc_subset_Icc (h3 _ (hb0 (hsy' _ m1))).1 (h3 _ (hb0 (hsy' _ m2))).2
  refine ⟨τ (-r), hI ▸ mem_univ _, τ r, hI ▸ mem_univ _, hρm m1 m2 (by linarith), fun _ _ => hI ▸ mem_univ _, hai.mono hsub, ?_⟩
  rw [h1]
  exact N28_2Fin.arc_of_fol (by linarith) hαc (hac.mono hsub) ⟨hρc, hρm, fun y hy => OnePoint.coe_injective
    ((h.wall _ (hb1 (hsy' y hy))).symm.trans (F_eq hF3 (hfm hy)))⟩

variable {ι : Type} {y : ι → ℝ → ℂ} {z : ι → ℂ}

theorem trl_zero : translate ((0 : ℝ) : ℂ) = id := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe w => exact congrArg pt (show w + ((0 : ℝ) : ℂ) = w by simp)

/-- **A good stage goes through a contact in a cap along one ray.** -/
theorem kap_thr {k : ℝ} (hk : flowing k) {S : Set Sample} (hRg : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) {w : Word} {X : Stage} {g : HField}
    (G : StageGoodD k S w X g) {h : PlaneField} {θ : ℝ} {b : ι → Passage}
    (hb : ∀ i, (b i).pos = y i ∧ (b i).I = univ ∧ (b i).offset = -θ * chi k) (hP : ∀ i, PairOk k S (U := ⊤) h a (b i))
    (hR : ∀ i, Ridge (y i) (z i)) (hr : ∀ i i' a b, y i a = y i' b → CR (y i) (y i') a b)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hfin : MapsTo F half (onSphere ⊤)) (hI : a.I = univ)
    (hl : ∀ t, LocArc a.pos t) (hN : Nwl F y₀ e a ρ δ) {A : ℂ → ℝ} (hA : Lift H (localCoord F) A)
    (hfld : g = coordField hWin (localCoord F) A (chi k) (shift h (θ * chi k))) {q : ℝ} (hq : -2 < q)
    {U : Set ℝ} (hU : U ∈ 𝓝 y₀) (hUr : ∀ y ∈ U, 0 < e.sign * y) (hUq : ∀ y ∈ U, w.cum e |y| = q)
    (hC : Cvd X.path F fun i => crv (y i) (z i)) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (hTx : X.path.run T = realPt y₀) :
    ∃ i, X.path.throughVisit T F (crv (y i) (z i)) := by
  obtain ⟨r₀, hr₀, HR⟩ := kap hF hi hfin hI hl hN A
  obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ y in 𝓝 y₀, y ∈ U from hU)
  have hr' : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  obtain ⟨c1, c2, c3, c4⟩ := HR _ hr' (min_le_left _ _)
  have hb' : ∀ y ∈ Ioo (y₀ - min r₀ r₁) (y₀ + min r₀ r₁), y ∈ U := fun y hy => h2 y (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1, min_le_right r₀ r₁], by linarith [hy.2, min_le_right r₀ r₁]⟩)
  have hcap : points (win (H ∩ ball (y₀ : ℂ) (min r₀ r₁))) ⊆ H := fun z hz => (interior_subset hz).1
  have hd : DifferentiableOn ℂ (localCoord F) H := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (hA.2 z hz).1).differentiableWithinAt
  have hinj : InjOn (localCoord F) H := fun u hu v hv e => by
    have h1 : ∀ {z : ℂ}, z ∈ H → F (pt z) = pt (localCoord F z) := fun {z} hz => by
      obtain ⟨v, -, e⟩ := hfin (show pt z ∈ half from ⟨z, hz, rfl⟩)
      show _ = pt (value (F (pt z))); rw [← e]; rfl
    exact OnePoint.coe_injective (hi ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ((h1 hu).trans ((congrArg pt e).trans (h1 hv).symm)))
  let D : Receiver := ⟨y₀, min r₀ r₁, e, F, A⟩
  have hm : D.meets a w q := ⟨hr', ⟨isOpen_Ioo, isConnected_Ioo (by show y₀ - _ < y₀ + _; linarith), fun y hy => hUr y (hb' y hy),
    fun y hy => hUq y (hb' y hy)⟩, c1, c2, hd.mono hcap, ⟨hA.1.mono hcap, fun z hz => hA.2 z (hcap hz)⟩, c4⟩
  have htr : D.transports (U := ⊤) k θ h ⟨w, 0, g, X⟩ := by
    refine ⟨c3, ?_⟩
    show restrictField D.cap g = _
    rw [hfld]
    exact N21_2.restrictField_pullAdd (U := ⊤) (V := hWin) hcap hd hinj (fun _ _ => mem_univ _) (continuousOn_const.mul hA.1) _
  have h0 : X.path.map (translate ((0 : ℝ) : ℂ)) = X.path := by rw [trl_zero]; exact N1_1.map_id _
  exact arc_thr hk hRg hRd G hb hP hR hr hq hm htr (P := 0) (Ψ := F) (by rw [trl_zero]; rfl) (A := X.path) h0.symm hC hT
    (x := y₀) ⟨by show y₀ - _ < y₀; linarith, by show y₀ < y₀ + _; linarith⟩ (by rw [add_zero]; exact hTx)

end IGBlueprint.Lib.N63_3Fin
