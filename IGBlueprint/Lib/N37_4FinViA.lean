import IGBlueprint.Lib.N37_4FinLen

/-!
# Node 37.4: slit views of closed pockets

`strip ε`: the map `(ε / π) log (1 + z)` takes the half plane into the strip of height `ε` and the interval `(-1, ∞)` onto the line.
`Rays.view_closed`: the chart of the lens after the strip map gives a slit view along both banks of a closed pocket. The holes of the pocket have
positive height in the chart of the lens.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {U : Window} {a : Ray} {p : Seed} {d : SlitFace}

/-! ### The strip map -/

def strip (ε : ℝ) (z : ℂ) : ℂ := ((ε / π : ℝ) : ℂ) * Complex.log (1 + z)

theorem one_add_slit {z : ℂ} (hz : z ∈ H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1)) : 1 + z ∈ slitPlane := by
  rcases hz with hz | ⟨x, hx, rfl⟩
  · exact Or.inr (by simpa using (show (0 : ℝ) < z.im from hz).ne')
  · exact Or.inl (by simp only [add_re, one_re, ofReal_re]; linarith [show (-1 : ℝ) < x from hx])

theorem strip_cont (ε : ℝ) : ContinuousOn (strip ε) (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioi (-1)) :=
  continuousOn_const.mul (ContinuousOn.clog (by fun_prop) fun _ hz => one_add_slit hz)

theorem strip_diff (ε : ℝ) : DifferentiableOn ℂ (strip ε) H :=
  (differentiableOn_const _).mul (DifferentiableOn.clog (by fun_prop) fun _ hz => one_add_slit (Or.inl hz))

theorem strip_inj {ε : ℝ} (hε : 0 < ε) : InjOn (strip ε) H := by
  intro z hz w hw h
  have h1 : ((ε / π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hε Real.pi_pos).ne'
  have h2 := congrArg cexp (mul_left_cancel₀ h1 h)
  rw [Complex.exp_log (slitPlane_ne_zero (one_add_slit (Or.inl hz))), Complex.exp_log (slitPlane_ne_zero (one_add_slit (Or.inl hw)))] at h2
  exact add_left_cancel h2

theorem strip_im {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ H) : 0 < (strip ε z).im ∧ (strip ε z).im < ε := by
  have h1 : (strip ε z).im = ε / π * (1 + z).arg := by unfold strip; rw [Complex.im_ofReal_mul, Complex.log_im]
  have hz' : (0 : ℝ) < (1 + z).im := by have h : (0 : ℝ) < z.im := hz; simpa using h
  have h2 : 0 < (1 + z).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => by
    exact hz'.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have h3 : (1 + z).arg < π := Complex.arg_lt_pi_iff.2 (Or.inr hz'.ne')
  have h4 : 0 < ε / π := div_pos hε Real.pi_pos
  rw [h1]
  refine ⟨mul_pos h4 h2, ?_⟩
  calc ε / π * (1 + z).arg < ε / π * π := mul_lt_mul_of_pos_left h3 h4
    _ = ε := div_mul_cancel₀ _ Real.pi_pos.ne'

/-- The strip map on the line. -/
def stripR (ε x : ℝ) : ℝ := ε / π * Real.log (1 + x)

theorem strip_real (ε : ℝ) {x : ℝ} (hx : -1 < x) : strip ε (x : ℂ) = (stripR ε x : ℂ) := by
  unfold strip stripR
  rw [Complex.ofReal_mul, Complex.ofReal_log (by linarith)]; push_cast; rfl

theorem stripR_mono {ε : ℝ} (hε : 0 < ε) : StrictMonoOn (stripR ε) (Ioi (-1)) := fun x hx y _ h =>
  mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith [show (-1 : ℝ) < x from hx]) (by linarith)) (div_pos hε Real.pi_pos)

theorem stripR_zero (ε : ℝ) : stripR ε 0 = 0 := by simp [stripR]

theorem stripR_onto {ε : ℝ} (hε : 0 < ε) (y : ℝ) : ∃ x > -1, stripR ε x = y := by
  refine ⟨Real.exp (π / ε * y) - 1, by linarith [Real.exp_pos (π / ε * y)], ?_⟩
  unfold stripR
  rw [add_sub_cancel, Real.log_exp]
  field_simp

/-! ### The view of a closed pocket -/

theorem opn_time (s₀ t₀ : ℝ) (e' : Side) : (opn s₀ t₀).map (SlitFace.time e') = if s₀ = 0 then none else some (e'.select (lt t₀) (lt s₀)) := by
  unfold opn; split_ifs <;> rfl

/-- **The view of a closed pocket.** -/
theorem Rays.view_closed (r : Rays U a) (hd : d.valid p U a) {v : ℝ × ℝ} (hv : d.closes = some v) :
    ∃ w : SlitView, w.followsBanks d U a := by
  obtain ⟨hp1, hp2, -⟩ := (hd.2.2.1 v hv).1
  obtain ⟨T, hT, hT1, hT2⟩ := Rays.exists_two hp1 hp2
  obtain ⟨e, m⟩ := r.mate T hT
  obtain ⟨s₀, s₁, t₀, t₁, P, ho, rfl, hC⟩ := r.of_valid hd hv m hT1 hT2
  obtain ⟨l, hb, -, hdom, hen, hex⟩ := P.lens m.ln p
  have hz0 : (sheets p 0 e.sequence 0).pos = e.tipLog := sheet_zero m.ln.fine p 0
  have hz1 : (sheets p 0 e.sequence 1).pos = deck 1 ∘ e.tipLog := (sheet_line m.ln.fine p 0 1).2.1
  have hfl := m.ln.fine.line
  have hgl := m.ln.line'
  obtain ⟨u₀, u₁, w₀, w₁, τ, σ, K⟩ := exists_clocks (a := sheets p 0 e.sequence 0) (c := sheets p 0 e.sequence 1) (by rw [hz0]; exact hfl)
    (by rw [hz1]; exact hgl) hb.1.1 hb.1.2.2
  rw [hz0, hz1] at K
  have I₀ : s₀ ∈ Icc (0 : ℝ) 1 := ⟨P.cell.s0, (P.cell.slt.le.trans P.cell.s1)⟩
  have I₁ : s₁ ∈ Icc (0 : ℝ) 1 := ⟨(P.cell.s0.trans P.cell.slt.le), P.cell.s1⟩
  have I₀' : t₀ ∈ Icc (0 : ℝ) 1 := ⟨P.cell.t0, (P.cell.tlt.le.trans P.cell.t1)⟩
  have I₁' : t₁ ∈ Icc (0 : ℝ) 1 := ⟨(P.cell.t0.trans P.cell.tlt.le), P.cell.t1⟩
  obtain rfl : u₀ = s₀ := lineArc_injOn hfl ⟨K.s0, K.slt.le.trans K.s1⟩ I₀ (OnePoint.coe_injective (K.entry.symm.trans hen))
  obtain rfl : u₁ = s₁ := lineArc_injOn hfl ⟨K.s0.trans K.slt.le, K.s1⟩ I₁ (OnePoint.coe_injective (K.exit.symm.trans hex))
  obtain rfl : w₀ = t₀ := lineArc_injOn hgl ⟨K.t0, K.tlt.le.trans K.t1⟩ I₀'
    ((OnePoint.coe_injective (K.entry'.symm.trans hen)).trans P.cell.opening)
  obtain rfl : w₁ = t₁ := lineArc_injOn hgl ⟨K.t0.trans K.tlt.le, K.t1⟩ I₁'
    ((OnePoint.coe_injective (K.exit'.symm.trans hex)).trans P.cell.closing)
  have hs1 : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨K.s0.trans_lt K.slt, P.s1⟩
  have ht1 : w₁ ∈ Ioo (0 : ℝ) 1 := ⟨K.t0.trans_lt K.tlt, P.t1⟩
  have hphys : l.physical = reg e u₀ u₁ w₀ w₁ := by show cexp '' points l.dom = _; rw [hdom]; rfl
  have hinj : InjOn cexp (points l.dom) := by
    intro x hx y hy h
    rw [hdom] at hx hy
    exact (bijOn_gap hfl m.ln.below).injOn (pk_image_iff.1 (P.cell.inside_gap hfl hgl m.ln.below hx))
      (pk_image_iff.1 (P.cell.inside_gap hfl hgl m.ln.below hy)) h
  obtain ⟨hD, hI, him⟩ := phys_uni K.ok hinj
  rw [hphys] at him
  have hs0 : u₀ < 1 := K.slt.trans P.s1
  have hcont := phys_cont hb.1.1 K.ok hen K.s0 hs0
  -- the holes
  obtain ⟨ε, hε, hh⟩ : ∃ ε > 0, ∀ z ∈ H, phys l z ∉ points U → ε < z.im := by
    obtain ⟨Kc, hKc, h1, h2⟩ := P.reg_closure m.ln
    obtain ⟨ε, hε, h3⟩ := exists_height hD hI (hKc.inter_right U.isOpen.isClosed_compl) (K := Kc ∩ (points U)ᶜ) (by
      rintro w ⟨hw, hwU⟩
      rw [him]
      exact (h2 hw).resolve_right fun h => hwU (r.trace_sub m h))
    exact ⟨ε, hε, fun z hz hzU => h3 z hz ⟨h1 (subset_closure (him ▸ ⟨z, hz, rfl⟩)), hzU⟩⟩
  have hpos : ∀ t ≤ T, cexp (e.tipLog t) = posAt U a t := fun t ht => by rw [m.ln.fine.exp, m.eta r.fine ht]
  have hx0 : ∀ {x : ℝ}, -1 < x → 0 < x → 0 < stripR ε x := fun hx h => by
    rw [← stripR_zero ε]; exact stripR_mono hε (by norm_num) hx h
  have hx1 : ∀ {x : ℝ}, -1 < x → x < 0 → stripR ε x < 0 := fun hx h => by
    rw [← stripR_zero ε]; exact stripR_mono hε hx (by norm_num) h
  have hst : ∀ z ∈ H, strip ε z ∈ H := fun z hz => (strip_im hε hz).1
  have hreal : ∀ {y : ℝ}, y ≠ 0 → ((y : ℝ) : ℂ) ∈ closure H \ {0} := fun hy => ⟨ofReal_clH _, by simpa using hy⟩
  have b₀ : ∀ {s : ℝ}, s ∈ Ioo u₀ u₁ → s ∈ Ioo (0 : ℝ) 1 ∧ lt s < lt u₁ := fun hs =>
    ⟨⟨K.s0.trans_lt hs.1, hs.2.trans P.s1⟩, (lt_lt_iff ⟨K.s0.trans_lt hs.1, hs.2.trans P.s1⟩ hs1).2 hs.2⟩
  have b₁ : ∀ {s : ℝ}, s ∈ Ioo w₀ w₁ → s ∈ Ioo (0 : ℝ) 1 ∧ lt s < lt w₁ := fun hs =>
    ⟨⟨K.t0.trans_lt hs.1, hs.2.trans P.t1⟩, (lt_lt_iff ⟨K.t0.trans_lt hs.1, hs.2.trans P.t1⟩ ht1).2 hs.2⟩
  have bt : ∀ (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → (d.between .right (lt s) ↔ s ∈ Ioo u₀ u₁) := fun s hs => by
    unfold SlitFace.between
    rw [hv, ho]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, (lt_lt_iff hs hs1).1 (h2 _ rfl)⟩
      rcases K.s0.eq_or_lt with h | h
      · rw [← h]; exact hs.1
      · exact (lt_lt_iff ⟨h, hs0⟩ hs).1 (h1 _ (ite_eq_right h.ne'))
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => ?_, fun w hw => ?_⟩
      · obtain ⟨h0, rfl⟩ := opn_some hu
        exact (lt_lt_iff ⟨K.s0.lt_of_ne' h0, hs0⟩ hs).2 h1
      · obtain rfl := Option.some.inj hw; exact (lt_lt_iff hs hs1).2 h2
  have bt' : ∀ (s : ℝ), s ∈ Ioo (0 : ℝ) 1 → (d.between .left (lt s) ↔ s ∈ Ioo w₀ w₁) := fun s hs => by
    unfold SlitFace.between
    rw [hv, ho]
    have h00 : u₀ = 0 ↔ w₀ = 0 := P.zero_iff m.ln
    have ht0 : w₀ < 1 := K.tlt.trans P.t1
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, (lt_lt_iff hs ht1).1 (h2 _ rfl)⟩
      rcases K.t0.eq_or_lt with h | h
      · rw [← h]; exact hs.1
      · exact (lt_lt_iff ⟨h, ht0⟩ hs).1 (h1 _ (ite_eq_right fun h' => h.ne' (h00.1 h')))
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => ?_, fun w hw => ?_⟩
      · obtain ⟨h0, rfl⟩ := opn_some hu
        exact (lt_lt_iff ⟨K.t0.lt_of_ne' fun h' => h0 (h00.2 h'), ht0⟩ hs).2 h1
      · obtain rfl := Option.some.inj hw; exact (lt_lt_iff hs ht1).2 h2
  refine Acc.view (φ := fun z => phys l (strip ε z)) (I := Ioi (-1)) (τ := fun x => τ (stripR ε x)) (σ := fun x => σ (stripR ε x)) r hd
    ⟨isOpen_Ioi, ordConnected_Ioi, by norm_num, hD.comp (strip_diff ε) hst, fun z hz w hw h => strip_inj hε hz hw (hI (hst z hz) (hst w hw) h),
      fun z hz => ?_, ?_, ?_, fun x hx h => ?_, fun x hx y hy h => ?_, fun s hs hb' => ?_, fun x hx h => ?_, fun x hx y hy h => ?_, fun s hs hb' => ?_⟩
  · rw [hC]
    refine ⟨him ▸ ⟨_, hst z hz, rfl⟩, by_contra fun h => ?_⟩
    exact lt_asymm (hh _ (hst z hz) h) (strip_im hε hz).2
  · refine hcont.comp (strip_cont ε) ?_
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact subset_closure (hst z hz)
    · show strip ε (x : ℂ) ∈ _; rw [strip_real ε hx]; exact ofReal_clH _
  · show phys l (strip ε 0) = _
    have h1 : strip ε 0 = 0 := by simp [strip]
    rw [h1, phys_zero hen K.s0 hs0, ho, opn_time]
    split_ifs with h
    · rfl
    · exact hpos _ (((lt_lt_iff ⟨K.s0.lt_of_ne' h, hs0⟩ hs1).2 K.slt).le.trans hT1)
  · obtain ⟨s, hs, he⟩ := K.rt _ (hx0 hx h)
    obtain ⟨b1, b2⟩ := b₀ hs
    have h2 : τ (stripR ε x) ≤ T := by rw [he]; exact b2.le.trans hT1
    refine ⟨N28_2Fin.low_alive hT h2, by show d.between _ (τ (stripR ε x)); rw [he]; exact (bt s b1).2 hs, ?_⟩
    show phys l (strip ε (x : ℂ)) = _
    rw [strip_real ε hx, phys_eq K.ok (hreal (hx0 hx h).ne'), K.right _ (hx0 hx h), hpos _ h2]
  · exact K.rm (hx0 hx.1 hx.2) (hx0 hy.1 hy.2) (stripR_mono hε hx.1 hy.1 h)
  · obtain ⟨s', hs', rfl⟩ := N29_5Fin.exists_lt s
    obtain ⟨y, hy, he⟩ := K.rs s' ((bt s' hs').1 hb')
    obtain ⟨x, hx, rfl⟩ := stripR_onto hε y
    refine ⟨x, hx, ?_, he⟩
    by_contra! h
    exact absurd ((stripR_mono hε).monotoneOn hx (by norm_num) h) (by rw [stripR_zero]; exact not_le.2 hy)
  · obtain ⟨s, hs, he⟩ := K.lt' _ (hx1 hx h)
    obtain ⟨b1, b2⟩ := b₁ hs
    have h2 : σ (stripR ε x) ≤ T := by rw [he]; exact b2.le.trans hT2
    refine ⟨N28_2Fin.low_alive hT h2, by show d.between _ (σ (stripR ε x)); rw [he]; exact (bt' s b1).2 hs, ?_⟩
    show phys l (strip ε (x : ℂ)) = _
    rw [strip_real ε hx, phys_eq K.ok (hreal (hx1 hx h).ne), K.left _ (hx1 hx h), Function.comp_apply, N29_5Fin.exp_deck, hpos _ h2]
  · exact K.lm (hx1 hx.1 hx.2) (hx1 hy.1 hy.2) (stripR_mono hε hx.1 hy.1 h)
  · obtain ⟨s', hs', rfl⟩ := N29_5Fin.exists_lt s
    obtain ⟨y, hy, he⟩ := K.ls s' ((bt' s' hs').1 hb')
    obtain ⟨x, hx, rfl⟩ := stripR_onto hε y
    refine ⟨x, hx, ?_, he⟩
    by_contra! h
    exact absurd ((stripR_mono hε).monotoneOn (by norm_num) hx h) (by rw [stripR_zero]; exact not_le.2 hy)

end IGBlueprint.Lib.N37_4Fin
