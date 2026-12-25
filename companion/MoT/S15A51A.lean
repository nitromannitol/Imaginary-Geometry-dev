import MoT.S16RBA
import MoT.Sk15Def
import MoT.S13C0

/-!
# 15.A51, part A: the sector of one bead in the chart `z ↦ a z`, and the contacts of a chord near `0`

`sector_dil`: the left sector of the field `h(a ·) + Q log a` with the chord `c` is the left sector of the field `h` with the chord `a c`
(the half-plane form of `S16RB.slit_chart`; both walls have their own change of clock).
`contact_stub`: contacts which accumulate at `0` are seen by every stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MoT.Anc

namespace MoT.S15A51

open MoT.S16RB (mul Moved exists_time mul_pt mul_real mul_inj mul_sdiff half_mul extended_mul isComp_mul chg_mul mul_inv_right)
open Lib.N14_1 (rayFun rayFun_lt continuousOn_rayFun)

variable {γ : ℝ}

/-! ## The real ray in another chart -/

/-- The real ray is its own image, as a curve. -/
theorem ray_map (s : Side) {b : ℝ} (hb : 0 < b) : (rayCurve s).map (mul (b : ℂ)) = rayCurve s := by
  have hF := continuousOn_rayFun s
  have hc : Continuous (mul (b : ℂ)) := continuous_mulSph (Complex.ofReal_ne_zero.2 hb.ne')
  rw [S13C0.rayCurve_ofFun, Lib.N62_7Fin.map_ofFun hF (hc.comp_continuousOn hF)]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t + b * t := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · simp
    · have := mul_pos hb h; linarith [ht.2]
  refine Lib.N62_7Fin.ofFun_reparam (φ := fun t => b * t / (1 - t + b * t)) hF ⟨fun t ht u hu htu => ?_, fun t ht => ?_, fun v hv => ?_⟩
    fun t ht => ?_
  · show b * t / (1 - t + b * t) ≤ b * u / (1 - u + b * u)
    rw [div_le_div_iff₀ (hd t ht) (hd u hu)]
    nlinarith [mul_le_mul_of_nonneg_left htu hb.le]
  · have := mul_nonneg hb.le ht.1
    exact ⟨div_nonneg this (hd t ht).le, (div_le_one (hd t ht)).2 (by linarith [ht.2])⟩
  · have h0 : 0 < b * (1 - v) + v := by
      rcases eq_or_lt_of_le hv.1 with rfl | h
      · simpa using hb
      · have := mul_nonneg hb.le (sub_nonneg.2 hv.2); linarith
    have h1 := mul_nonneg hb.le (sub_nonneg.2 hv.2)
    refine ⟨v / (b * (1 - v) + v), ⟨div_nonneg hv.1 h0.le, (div_le_one h0).2 (by linarith)⟩, ?_⟩
    have h2 : 1 - v / (b * (1 - v) + v) + b * (v / (b * (1 - v) + v)) = b / (b * (1 - v) + v) := by
      field_simp; ring
    show b * (v / (b * (1 - v) + v)) / (1 - v / (b * (1 - v) + v) + b * (v / (b * (1 - v) + v))) = v
    rw [h2]; field_simp
  · rcases eq_or_lt_of_le ht.2 with rfl | h
    · have e : b * 1 / (1 - 1 + b * 1) = 1 := by field_simp; ring
      show rayFun s (b * 1 / (1 - 1 + b * 1)) = mul b (rayFun s 1)
      rw [e]
      simp [rayFun]
      rfl
    · have h1 : b * t / (1 - t + b * t) < 1 := (div_lt_one (hd t ht)).2 (by linarith)
      show rayFun s (b * t / (1 - t + b * t)) = mul b (rayFun s t)
      rw [rayFun_lt s h1, rayFun_lt s h, mul_real]
      congr 1
      have h2 : (1 : ℝ) - t ≠ 0 := by linarith
      have h3 := (hd t ht).ne'
      have h4 : 1 - b * t / (1 - t + b * t) = (1 - t) / (1 - t + b * t) := by field_simp; ring
      rw [h4]; field_simp

theorem moved_ray (s : Side) {b : ℝ} (hb : 0 < b) : ∃ τ, Moved (b : ℂ) τ (rayCurve s) (rayCurve s) := by
  obtain ⟨τ, h⟩ := exists_time (Complex.ofReal_ne_zero.2 hb.ne') (rayCurve s)
  rw [ray_map s hb] at h
  exact ⟨τ, h⟩

/-! ## The pieces between two walls -/

variable {b : ℂ} {τ : Side → ℝ ≃o ℝ} {A A' : Side → Curve}

/-- The piece in the chart `z ↦ b z`, with the times on each wall read on its own clock. -/
def move (b : ℂ) (τ : Side → ℝ ≃o ℝ) (p : Piece) : Piece :=
  ⟨mul b '' p.U, mul b ∘ p.F, fun s => τ s (p.a s), fun s => τ s (p.b s), fun s x => τ s (p.u s x)⟩

theorem runs_move {τ : ℝ ≃o ℝ} {c c' : Curve} (h : Moved b τ c c') {F : SphereMap} {s : Side} {x y : ℝ} {u : ℝ → ℝ}
    (hr : RunsAlong F s c x y u) : RunsAlong (mul b ∘ F) s c' (τ x) (τ y) fun v => τ (u v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
  refine ⟨h.zero ▸ τ.monotone h0, τ.strictMono h1, h.one ▸ τ.monotone h2, τ.continuous.comp_continuousOn h3,
    fun v hv w hw hvw => τ.strictMono (h4 hv hw hvw), ?_, fun v hv => ?_⟩
  · rw [← τ.image_Ioo, ← h5, image_image]
  · rw [h.run, ← h6 v hv]; rfl

theorem piece_move {K : Region} (hK : mul b '' K = K) (h : ∀ s, Moved b (τ s) (A s) (A' s)) {p : Piece} (hp : IsPiece K A p) :
    IsPiece K A' (move b τ p) := by
  have hb := (h .left).ne
  refine ⟨?_, fun s => ⟨⟨extended_mul hb (hp.2 s).1.1, ?_, ?_⟩, runs_move (h s) (hp.2 s).2⟩⟩
  · have := isComp_mul hb hp.1
    rwa [mul_sdiff hb, hK, image_union, ← (h .left).trace, ← (h .right).trace] at this
  · show mul b (p.F (pt 0)) = (A' s).run (τ s (p.a s))
    rw [(h s).run, (hp.2 s).1.2.1]
  · show mul b (p.F pole) = (A' s).run (τ s (p.b s))
    rw [(h s).run, (hp.2 s).1.2.2]

/-- The list in the other chart. The fields of the pieces are the same. -/
def moveList (b : ℂ) (τ : Side → ℝ ≃o ℝ) (d : CutData) : CutData := ⟨d.idx, fun m => move b τ (d.piece m), d.out⟩

/-- **A list of the pieces of one bead goes to a list of the pieces.** -/
theorem of_move {n : ℕ} {B : (Fin n → Curve) → Side → Curve} {q : Dec hWin n} {a : ℝ} (ha : 0 < a)
    (h : ∀ s, Moved ((a : ℂ)⁻¹) (τ s) (B q.2 s) (B (mulDec γ a q).2 s)) {d : CutData} (hd : d.Of γ half B (RawChain.single q)) :
    (moveList ((a : ℂ)⁻¹) τ d).Of γ half B (RawChain.single (mulDec γ a q)) := by
  have hne := (h .left).ne
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hK : mul ((a : ℂ)⁻¹) '' half = half := by rw [← Complex.ofReal_inv]; exact half_mul (inv_pos.2 ha)
  have hK' : mul (((a : ℂ)⁻¹)⁻¹) '' half = half := by rw [inv_inv]; exact half_mul ha
  obtain ⟨h1, h2, h3, h4⟩ := hd
  refine ⟨fun m l' g hm => ?_, fun m m' hm hm' hi hU => ?_, fun i l h' c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨l, f, c, e1, hp, rfl⟩ := h1 m l' g hm
    obtain ⟨i0, rfl⟩ := S13C0.single_eq e1
    have hsub : mul ((a : ℂ)⁻¹) '' (d.piece m).U ⊆ half := by
      refine (image_mono ?_).trans hK.subset
      obtain ⟨z, -, e⟩ := hp.1
      rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    refine ⟨0, (mulDec γ a (f, c)).1, (mulDec γ a (f, c)).2, ?_, piece_move hK h hp, ?_⟩
    · show RawChain.single _ (d.idx m) = _
      rw [i0]; rfl
    · exact (chg_mul γ ha0 (conf_mul_half ha) (hp.2 .left).1.1 hsub f).symm
  · exact h2 m m' hm hm' hi ((mul_inj hne).image_injective hU)
  · obtain ⟨rfl, e⟩ := S13C0.single_eq hi
    have hc : c = (mulDec γ a q).2 := (congrArg Prod.snd e).symm
    subst hc
    obtain ⟨m, hm, hi, hU⟩ := h3 0 0 q.1 q.2 rfl _ (piece_move hK' (fun s => (h s).symm) hp)
    refine ⟨m, hm, hi, ?_⟩
    show mul ((a : ℂ)⁻¹) '' (d.piece m).U = p.U
    rw [hU]
    show mul ((a : ℂ)⁻¹) '' (mul (((a : ℂ)⁻¹)⁻¹) '' p.U) = p.U
    rw [image_image]
    simp only [mul_inv_right hne, image_id']
  · rw [show lab (moveList ((a : ℂ)⁻¹) τ d).out m < lab (moveList ((a : ℂ)⁻¹) τ d).out m' ↔ lab d.out m < lab d.out m' from Iff.rfl, h4 m m' hm hm']
    have hl : ∀ i, lab (RawChain.single (mulDec γ a q)) i = lab (RawChain.single q) i := fun i => by
      by_cases hi : i = 0 <;> simp [lab, RawChain.single, hi]
    show _ ↔ lab _ (d.idx m) < lab _ (d.idx m') ∨ (d.idx m = d.idx m' ∧ τ .left _ < τ .left _)
    rw [hl, hl, (τ .left).lt_iff_lt]

/-- One field with one chord. -/
def one (h : HField) (c : Curve) : RawChain (Dec hWin 1) := RawChain.single (h, fun _ => c)

theorem good_one {c : Curve} (hc : Sk15.ArmGood c) (h : HField) (i : Fin 2) :
    ∀ j l g d, one h c j = some (l, g, d) → S13C0.GoodWalls (walls i d) := fun j l g d e => by
  obtain ⟨-, e'⟩ := S13C0.single_eq e
  obtain ⟨-, rfl⟩ := Prod.mk.inj e'
  exact S13C0.goodWalls_chord (c := fun _ => c) hc.simple hc.order _

/-- **The left sector in another chart.** -/
theorem sector_dil {a : ℝ} (ha : 0 < a) (h : HField) {c : Curve} (hc : Sk15.ArmGood c) (hc' : Sk15.ArmGood (c.map (mul (a : ℂ)))) :
    sector γ 0 (one (chg γ hWin (mulChart a) h) c) = sector γ 0 (one h (c.map (mul (a : ℂ)))) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hai : (0 : ℝ) < a⁻¹ := inv_pos.2 ha
  set c' := c.map (mul (a : ℂ)) with hcc
  have e : mulDec γ (a : ℂ) (h, fun _ : Fin 1 => c') = (chg γ hWin (mulChart a) h, fun _ : Fin 1 => c) := by
    refine Prod.ext rfl (funext fun _ => ?_)
    show (c.map (mul (a : ℂ))).map (mul ((a : ℂ)⁻¹)) = c
    rw [Lib.N73_1Fin.map_map_univ _ (continuous_mulSph ha0) (continuous_mulSph (inv_ne_zero ha0))]
    show c.map (mul ((a : ℂ)⁻¹) ∘ mul (a : ℂ)) = c
    rw [mulSph_comp, inv_mul_cancel₀ ha0, mulSph_one]
    exact Lib.N1_1.map_id _
  obtain ⟨τl, hl⟩ := moved_ray .left hai
  obtain ⟨τr, hr⟩ := exists_time (inv_ne_zero ha0) c'
  have hr' : Moved ((a : ℂ)⁻¹) τr c' c := by
    have := congrArg (fun q : Dec hWin 1 => q.2 0) e
    exact (show c'.map (mul ((a : ℂ)⁻¹)) = c from this) ▸ hr
  rw [Complex.ofReal_inv] at hl
  have hm : ∀ s, Moved ((a : ℂ)⁻¹) (s.select τl τr) (walls 0 (fun _ : Fin 1 => c') s)
      (walls 0 (mulDec γ (a : ℂ) (h, fun _ : Fin 1 => c')).2 s) := by
    rw [e]
    intro s
    cases s
    · simpa [walls, Side.select] using hl
    · simpa [walls, Side.select] using hr'
  obtain ⟨⟨d, hd⟩, h1⟩ := S13C0.sector_chain (γ := γ) (S13C0.labelled_single (h, fun _ : Fin 1 => c')) 0 (good_one hc' h 0)
  have h2 := (S13C0.sector_chain (γ := γ) (S13C0.labelled_single (chg γ hWin (mulChart a) h, fun _ : Fin 1 => c)) 0
    (good_one hc _ 0)).2 _ (e ▸ of_move ha hm hd)
  exact h2.trans (h1 d hd).symm

/-! ## Contacts near `0` -/

/-- If the contacts of a simple chord with the left ray accumulate at `0`, every stub has one. -/
theorem contact_stub {c : Curve} (hs : c.Simple) (h0 : c.start = pt 0)
    (hn : ∀ ε : ℝ, 0 < ε → ∃ x ∈ Side.left.ray, |x| < ε ∧ realPt x ∈ c.trace) {r : ℝ} (hr : 0 < r) :
    ∃ y : ℝ, 0 < y ∧ realPt (-y) ∈ (c.stub r).trace := by
  set T := c.firstTime (Lib.N6_3.outside c.start r) with hT
  have hT0 : 0 < T := Lib.N6_3.firstTime_outside_pos c hr
  have hT1 : T ≤ 1 := (Lib.N37_3.firstTime_mem c _).2
  have hrun := Lib.N1_2.continuousOn_run c
  have hK : IsCompact (c.run '' Icc T 1) := isCompact_Icc.image_of_continuousOn (hrun.mono (Icc_subset_Icc_left hT0.le))
  have hn0 : pt 0 ∉ c.run '' Icc T 1 := by
    rintro ⟨t, ht, e⟩
    have := hs ⟨hT0.le.trans ht.1, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm)
    linarith [ht.1]
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, realPt x ∉ c.run '' Icc T 1 := by
    have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    refine hc.continuousAt.eventually (p := fun q => q ∉ c.run '' Icc T 1) (hK.isClosed.isOpen_compl.mem_nhds ?_)
    simpa [realPt] using hn0
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨x, hx, hxε, t, ht, e⟩ := hn ε hε
  have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
  refine ⟨-x, neg_pos.2 hx', ?_⟩
  rw [neg_neg, Lib.N6_3.stub_eq, Lib.N15_1.trace_part c le_rfl hT0.le hT1]
  refine ⟨t, ⟨ht.1, ?_⟩, e⟩
  by_contra hlt
  exact h2 (by simpa [Real.dist_eq] using hxε) ⟨t, ⟨(not_le.1 hlt).le, ht.2⟩, e⟩

end MoT.S15A51
