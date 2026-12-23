import IGBlueprint.Lib.N72_4FinVizCor

/-!
# Node 72.4, part 6: the wall after the first contact

`fstBStep`: after the first contact of a gate pair the second line is, in the pocket behind the contact, a chord which starts at the contact. The window is the image
of a small half disc at the corner of the pocket, its flat side is `(x - r', x)`, and the clock of the chord goes to `0` at the contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Scene bank_inj)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts HB_le hb_mono)
open QuantumZipper (Hbar)

variable {k : ℝ} {g : GatePair} {G : HField} {x r : ℝ} {f : Fld (hb x r)} {A : Curve} {t : ℝ} {φ : ℂ → ℂ} {α : ℂ → ℝ} {u v : ℝ} {ρ τ : ℝ → ℝ}
  {Γ Δ : ℝ≥0 → ℂ} {σ₁ σ₂ : ℝ → ℝ≥0} {s₁ t₁ : ℝ} {W : ℂ → ℂ} {αW : ℂ → ℝ} {a : Stage} {ρS : ℝ≥0 → ℝ≥0} {w : Word}

/-- The height at `x` as a boundary value on a small half disc. -/
theorem rd_bv {b : ℝ} (h : RdAt f (fun y => y) (fun _ => 0) x b) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ δ ∈ Ioc 0 ε, boundaryValue (restrictField (HB x δ) f) (Ioo (x-δ) (x+δ)) b := by
  obtain ⟨δ, hδ, -, -, -, -, h5⟩ := h.small hε
  refine ⟨δ, hδ, ?_⟩
  have hle : HB x δ ≤ hb x r := by rw [hb_eq]; exact HB_le (hb_mono (hδ.2.trans hεr))
  rwa [N27_3Fin.pullAdd_self hle] at h5

/-- The strand is not on the closed right half-line after its start. -/
theorem Cor.in_cut (C : Cor g k G u v Γ Δ σ₁ σ₂ s₁ t₁ W αW w a ρS) (M : Match k g G x r f A t φ α u v ρ τ) {R : ℝ} {z : ℂ} {t' : ℝ≥0}
    (hz : z ∈ Hbar) (hR : ‖z‖ < R) (h1 : σ₂ v < t') (e : W z = Δ t') : z ∈ cut R := by
  refine ⟨hz, hR, fun h0 => ?_⟩
  by_contra hn
  have h2 : 0 ≤ z.re := not_lt.1 hn
  have hre := real_of_im h0
  rcases h2.lt_or_eq with h3 | h3
  · obtain ⟨s, hs⟩ := C.S.onto t' h1.le
    have h4 : a.η s = z := bank_inj C.S.wedge.bank (N27_4Fin.reg_bar C.S.reg C.S.life s) hz (by rw [C.S.read, hs, e])
    exact C.S.miss s z.re (by simpa [Side.ray, Side.sign] using h3) (h4.trans hre)
  · rw [← h3, Complex.ofReal_zero] at hre
    rw [hre, C.zero' M] at e
    exact h1.ne (C.S.Δi e)

/-- **The view of the wall after the first contact.** -/
theorem Cor.view (hk : flowing k) {U : TestFamily} {h ε : ℝ} {O : Set ℂ} {T : HField} (C : Cor g k G u v Γ Δ σ₁ σ₂ s₁ t₁ W αW (Word.one .left 0 h) a ρS)
    (M : Match k g G x r f A t φ α u v ρ τ) (hε : 0 < ε) (hO : IsOpen O) (hOx : (g.first k G).pos u ∈ O) (hT : ∀ φ : HTest, tsupport φ ⊆ O → T φ = 0)
    (hU : (Word.one .left 0 h, a.path, coordField hWin W αW (chi k) (shift (G + T) (g.β * chi k))) ∈ U)
    (hF : boundaryValue (coordField hWin W αW (chi k) (shift (G + T) (g.β * chi k))) (Iio 0) (fh k h))
    (hR : RdAt f (fun y => y) (fun _ => 0) x (fh k h)) :
    ∃ tb, HasView k h 0 U f A t tb ε fun J τ => (∃ r' > 0, J = Ioo (x-r') x) ∧ Tendsto τ (𝓝[>] t) (𝓝 0) := by
  have hr := M.pos
  have hB := C.S.wedge.bank
  -- a half disc which goes into `O`
  have hxb : (x:ℂ) ∈ hbc x r := real_hbc.2 (by rw [sub_self, abs_zero]; exact hr)
  obtain ⟨d, hd, hdO⟩ := Metric.mem_nhdsWithin_iff.1 ((M.cont _ hxb).eventually_mem (hO.mem_nhds (by rw [M.at_]; exact hOx)))
  set e₀ := min (min ε d) r with he₀
  have he0 : 0 < e₀ := lt_min (lt_min hε hd) hr
  obtain ⟨δ, hδ, hbv⟩ := rd_bv hR he0 (min_le_right _ _)
  have d1 : δ ≤ ε := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have d2 : δ ≤ d := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have d3 : δ ≤ r := hδ.2.trans (min_le_right _ _)
  obtain ⟨R, Ψ, H, hΨ0, hΨ⟩ := C.slt M hδ.1 d3
  have hR0 := H.pos
  obtain ⟨V, hV⟩ := H.exists_win
  have hcut : ∀ z ∈ cut R, Ψ z ∈ hbc x δ ∧ φ (Ψ z) = W z := fun z hz => hΨ z hz.1 hz.2.1.le
  have hVd : points V ⊆ points (hb x δ) := by
    rw [hV]; rintro _ ⟨z, hz, rfl⟩
    exact mem_hb.2 ⟨H.up z hz.1 hz.2, (hΨ z (le_of_lt hz.1) (le_of_lt hz.2)).1.2⟩
  have hVr := hVd.trans (hb_pts_mono d3)
  set y₁ := (Ψ ((-R:ℝ):ℂ)).re with hy₁
  have hx0 : (Ψ ((0:ℝ):ℂ)).re = x := by rw [hΨ0]; exact Complex.ofReal_re x
  have hy1 : y₁ < x := by rw [← hx0]; exact H.lt
  have hfl := H.flt hV
  have hdJ := H.dJ_eq hV
  rw [hx0] at hfl hdJ
  -- the points of the flat side
  have hJs : ∀ y ∈ Ioo y₁ x, ∃ s ∈ Ioo (-R) 0, (y:ℂ) = Ψ ((s:ℝ):ℂ) := fun y hy => by
    have h1 : y ∈ (fun s : ℝ => (Ψ ((s:ℝ):ℂ)).re) '' Ioo (-R) 0 := by rw [H.side, hx0]; exact hy
    obtain ⟨s, hs, e⟩ := h1
    exact ⟨s, hs, by rw [H.eq_re ⟨hs.1.le, hs.2.le⟩]; exact congrArg _ e.symm⟩
  have hbar : ∀ ξ : ℝ, (ξ:ℂ) ∈ Hbar := fun ξ => (Complex.ofReal_im ξ).ge
  have hJd : Ioo y₁ x ⊆ Ioo (x-δ) (x+δ) := fun y hy => by
    obtain ⟨s, hs, e⟩ := hJs y hy
    exact abs_Ioo.1 (real_hbc.1 (by rw [e]; exact (hcut _ (real_cut hs)).1))
  have hWs : ∀ y ∈ Ioo y₁ x, ∃ s ∈ Ioo (-R) 0, (y:ℂ) = Ψ ((s:ℝ):ℂ) ∧ W s = φ y := fun y hy => by
    obtain ⟨s, hs, e⟩ := hJs y hy
    exact ⟨s, hs, e, by rw [e]; exact (hcut _ (real_cut hs)).2.symm⟩
  have hval : ∀ y (hy : y ∈ Ioo y₁ x) (ξ : ℝ), W ξ = φ y → ξ ∈ Ioo (-R) 0 ∧ (y:ℂ) = Ψ ((ξ:ℝ):ℂ) := fun y hy ξ hξ => by
    obtain ⟨s, hs, e, e'⟩ := hWs y hy
    have := Complex.ofReal_injective (bank_inj hB (hbar ξ) (hbar s) (hξ.trans e'.symm))
    rw [this]; exact ⟨hs, e⟩
  have hcrd := crd_pl (ε := δ) (InteractingSLE.Sec4.chiC_pos hk.1 hk.2) (V := V) (J := Ioo y₁ x) (O := O) hfl hVr hJd d3 M.cont M.inj M.diff M.maps M.lift M.field hB C.S.wedge.plate hT
    (fun z hz => by
      have h1 := hVd hz
      exact hdO ⟨by rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 h1).2.trans_le d2, hb_sub (hb_pts_mono d3 h1)⟩)
    (fun z hz => by
      rw [hV] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      exact ⟨q, hq.1, (hΨ q (le_of_lt hq.1) (le_of_lt hq.2)).2.symm⟩)
    (fun y hy => by obtain ⟨s, hs, -, e⟩ := hWs y hy; exact ⟨s, hs.2, e⟩)
    (fun y hy y' hy' hyy ξ ξ' e e' => by
      obtain ⟨h1, h2⟩ := hval y hy ξ e
      obtain ⟨h1', h2'⟩ := hval y' hy' ξ' e'
      refine (H.mono.lt_iff_lt ⟨h1.1.le, h1.2.le⟩ ⟨h1'.1.le, h1'.2.le⟩).1 ?_
      show (Ψ ((ξ:ℝ):ℂ)).re < (Ψ ((ξ':ℝ):ℂ)).re
      rw [← h2, ← h2']; simpa using hyy) hF hbv
  -- the clock
  obtain ⟨κ, c1, c2, c3, c4⟩ := strand_clock C.S
  obtain ⟨b, hb, hb1, w1, w2, w3⟩ := C.near M hR0
  have hvm : v ∈ Icc 0 t₁ := ⟨C.hv.1.le, C.hv.2.le⟩
  have hmt : MapsTo τ (Icc t b) (Icc 0 t₁) := fun q hq => ⟨hvm.1.trans (w3 q hq).1.1, (w3 q hq).1.2⟩
  have htv : τ t = v := M.time.2.2
  have mt : t ∈ Icc t b := ⟨le_rfl, hb.le⟩
  have hge : MapsTo (fun q => σ₂ (τ q)) (Icc t b) (Ici (σ₂ v)) := fun q hq => C.R'.mono.monotoneOn hvm (hmt hq) (w3 q hq).1.1
  have hcc : ContinuousOn (fun q => κ (σ₂ (τ q))) (Icc t b) := c2.comp (C.R'.cont.comp w1 hmt) hge
  have hcm : StrictMonoOn (fun q => κ (σ₂ (τ q))) (Icc t b) := fun q hq q' hq' h1 => c1 (hge hq) (hge hq') (C.R'.mono (hmt hq) (hmt hq') (w2 hq hq' h1))
  have hc0 : κ (σ₂ (τ t)) = 0 := by rw [htv, c3]
  have hsub : Ioc t b ⊆ Icc t b := Ioc_subset_Icc_self
  refine ⟨b, V, Ioo y₁ x, a.path, _, pl W φ, _, fun q => κ (σ₂ (τ q)), hVr, fun z hz => ?_, fun y hy => ?_, ⟨⟨x - y₁, by linarith, by rw [sub_sub_cancel]⟩, ?_⟩,
    ⟨.inl rfl, by rw [neg_zero]; exact hU, hcrd, fun y hy => ?_, M.time.1.1.le, hb, hb1, hcc.mono hsub, hcm.mono hsub, fun q hq => ?_⟩⟩
  · rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 (hVd hz)).2.trans_le d1
  · have := hJd hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have h1 : Tendsto (fun q => κ (σ₂ (τ q))) (𝓝[Icc t b] t) (𝓝 0) := by have := hcc t mt; rwa [ContinuousWithinAt, hc0] at this
    refine h1.mono_left ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT hb]; exact nhdsWithin_mono _ hsub
  · obtain ⟨s, hs, -, e⟩ := hWs y hy
    rw [pl_of hB (hbar s) e, neg_zero]; simpa using hs.2
  · have hq' := hsub hq
    obtain ⟨-, -, m1, m2, m3, m4⟩ := w3 q hq'
    obtain ⟨n1, z, hz, n2, n3⟩ := c4 _ (hge hq')
    have hlt : σ₂ v < σ₂ (τ q) := C.R'.mono hvm (hmt hq') (by rw [← htv]; exact w2 mt hq' hq.1)
    have hzc := C.in_cut M hz (m4 z hz n2) hlt n2
    obtain ⟨o1, o2⟩ := hcut z hzc
    have e : Ψ z = value (A.run q) := M.inj (hb_hbc_mono d3 o1) m1 (by rw [o2, n2, m3])
    have hpos : 0 < κ (σ₂ (τ q)) := by have := hcm mt hq' hq.1; simp only [hc0] at this; exact this
    refine ⟨⟨hpos, n1.2⟩, Ψ z, by rw [hdJ]; exact ⟨z, hzc, rfl⟩, by rw [e]; exact m2, ?_⟩
    rw [pl_of hB hz o2.symm]; exact n3

/-- **Part 6: the wall right after the first contact is a chord which starts there.** -/
theorem fstBStep : FstBStep := by
  intro k hk U' hU'
  obtain ⟨S, hS, hSb⟩ := one_height hk.1
  obtain ⟨T', hT', hT⟩ := exists_typ hk (Full.inter hU' hS)
  refine ⟨T', hT', fun g G x r f A t φ α u v ρ τ hg hh hG M hR _ _ hmin ε hε => ?_⟩
  obtain ⟨O, Γ, Δ, σ₁, σ₂, s₁, t₁, W, αW, a, ρS, T, hO, hOx, hT0, C, hU⟩ := exists_first hg (hT g G hg hh hG) M.con hmin
  have e : lam k - g.height k = fh k (g.height k / lam k - 2) := by
    have : lam k ≠ 0 := (N4_3.lam_pos hk.1).ne'
    unfold fh; field_simp; ring
  rw [e] at hR
  exact C.view hk M hε hO hOx hT0 hU.1 (hSb _ _ _ hU.2) hR

end IGBlueprint.Lib.N72_4Fin.Mg
