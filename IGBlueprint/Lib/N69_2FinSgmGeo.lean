import IGBlueprint.Lib.N69_2FinSgmTim
import IGBlueprint.Lib.N69_2FinSgmLns
import IGBlueprint.Lib.N69_2FinPcs

/-!
# Node 69.2, `SeamGerm`: the half disc at the seam in the logarithmic plane

`Fz u k a Ψ`: the chart of the first copy, from its outward half-plane, in the logarithmic coordinate. **`seam_disc`**: if the stem runs along the line `L` up to a time
after the seam, then `Fz` maps a half disc at `0` off the lines `L` and `deck 1 ∘ L`, its positive real points to `L` and its negative real points to `deck 1 ∘ L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc pk)
open IGBlueprint.Lib.N29_8Geo (il il_mem il_mono lt_il)
open IGBlueprint.Lib.N69_1Fin (ctr lg_small lg_diff)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {a : Arrival} {Ψ : SphereMap} {u : ℂ} {k : ℤ} {S : Curve} {l : ℝ} {L : ℝ → ℂ} {b : ℝ} {κ : ℝ → ℝ}

/-- The chart of the first copy, from its outward half-plane. -/
def fst (a : Arrival) (Ψ : SphereMap) : SphereMap := Ψ ∘ Rm a 0

theorem outF_first : outF a 0 Ψ = fst a Ψ := by
  funext x
  show coverShift (shfV a 0) (Ψ (Rm a 0 (exchange (exchange x)))) = _
  rw [N3_2.exchange_exchange, show shfV a 0 = 0 by unfold shfV; simp, shift_nil]; rfl

/-- The same in the logarithmic coordinate. -/
def Fz (u : ℂ) (k : ℤ) (a : Arrival) (Ψ : SphereMap) (z : ℂ) : ℂ := lk u k (fst a Ψ (pt z))

theorem arc_il (f : ℝ → ℂ) (r : ℝ) : lineArc f (il r) = pk (f r) := by rw [N29_5Fin.lineArc_mid (il_mem r), lt_il]

section Chart

variable (hS : StemGood u a S l) (hU : Unfold u a S l Ψ)
include hS hU

theorem fst_cont : ContinuousOn (fst a Ψ) (closure half) := by
  have h := outF_strip (i := 0) (gap_ne hS.slit.mid) hU
  rw [outF_first] at h; exact h.1.1.2

theorem fst_inj : InjOn (fst a Ψ) (closure half) := by
  have h := outF_strip (i := 0) (gap_ne hS.slit.mid) hU
  rw [outF_first] at h; exact h.2

theorem fst_half {z : ℂ} (hz : z ∈ H) : fst a Ψ (pt z) ∈ half := hU.sub ⟨_, (Rm_mob (gap_ne (i := 0) hS.slit.mid)).half.mapsTo ⟨z, hz, rfl⟩, rfl⟩

theorem fst_diff {z : ℂ} (hz : z ∈ H) : DifferentiableAt ℂ (localCoord (fst a Ψ)) z := by
  have h := outF_strip (i := 0) (gap_ne hS.slit.mid) hU
  rw [outF_first] at h
  exact h.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (half_ne_pole (fst_half hS hU hz))

omit hU in
theorem fst_zero : fst a Ψ (pt 0) = Ψ (realPt a.seam) := by
  show Ψ (Rm a 0 (pt 0)) = _
  rw [Rm_zero fun _ => gap_ne hS.slit.mid, show srcV a 0 = a.seam from ite_eq_left rfl]

/-- Behind the cover the chart is the slit chart. -/
theorem fst_cover {x : Sph} (hx : x ∈ closure half) : coverOut u (fst a Ψ x) = a.stem.hydroChart (Rm a 0 x) :=
  hU.cover ((Rm_mob (gap_ne hS.slit.mid)).closed hx)

theorem fst_cover_cont : ContinuousOn (fun z : ℂ => coverOut u (fst a Ψ (pt z))) {z | 0 ≤ z.im} :=
  ((hS.slit.contF.comp ((Rm_mob (gap_ne (i := 0) hS.slit.mid)).cont.comp OnePoint.continuous_coe).continuousOn
    fun _ hz => (Rm_mob (gap_ne hS.slit.mid)).closed (N4_5.pt_mem_closure_half hz))).congr fun _ hz => fst_cover hS hU (N4_5.pt_mem_closure_half hz)

theorem fst_cover_H {z : ℂ} (hz : z ∈ H) : coverOut u (fst a Ψ (pt z)) = pt ((hf a.stem ∘ localCoord (Rm a 0)) z) := by
  have hR := (Rm_mob (gap_ne (i := 0) hS.slit.mid)).at hz
  rw [fst_cover hS hU (subset_closure ⟨z, hz, rfl⟩), hR.1, hS.slit.f_pt (le_of_lt hR.2)]; rfl

/-- Behind the cover the interior points are off the stem. -/
theorem fst_off (hu : u ∈ H) {z : ℂ} (hz : z ∈ H) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : coverOut u (fst a Ψ (pt z)) ≠ coverOut u (S.run s) := fun h => by
  have hR := (Rm_mob (gap_ne (i := 0) hS.slit.mid)).at hz
  have h1 : coverOut u (fst a Ψ (pt z)) = pt (hf a.stem (localCoord (Rm a 0) z)) := by
    show coverOut u (Ψ (Rm a 0 (pt z))) = _
    rw [hR.1, show coverOut u (Ψ (pt _)) = _ from hU.cover (subset_closure ⟨_, hR.2, rfl⟩), hS.slit.f_pt (le_of_lt hR.2)]
  have h2 := (hS.slit.ext_sub_H (hS.slit.bij.mapsTo hR.2)).2
  refine h2 ?_
  show pt _ ∈ a.stem.trace
  have hc : ContinuousOn (coverOut u) S.trace := (N49_5Fin.toOut_cont hu).comp_continuousOn hS.cont
  rw [← h1, h, ← hS.image, N67_1Fin.trace_map' hc]
  exact ⟨_, N47_2Fin.run_mem _ hs, rfl⟩

theorem fz_diff (hu : u ∈ H) (δ : ℝ) : DifferentiableOn ℂ (Fz u k a Ψ) (halfDisk δ) := fun z hz => by
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have h1 : DifferentiableAt ℂ (N69_1Fin.lg u) (localCoord (fst a Ψ) z) :=
    (lg_diff hu).differentiableAt (ho.mem_nhds (half_pt (fst_half hS hU hz.1)).1)
  exact ((h1.comp z (fst_diff hS hU hz.1)).add_const _).differentiableWithinAt

theorem fz_inj (hu : u ∈ H) (δ : ℝ) : InjOn (Fz u k a Ψ) (halfDisk δ) := fun z hz w hw h =>
  OnePoint.coe_injective (fst_inj hS hU (subset_closure ⟨z, hz.1, rfl⟩) (subset_closure ⟨w, hw.1, rfl⟩) (lk_inj hu (fst_half hS hU hz.1) (fst_half hS hU hw.1) h))

end Chart

/-- What is used of the half disc at the seam. -/
structure Dsc (u : ℂ) (k : ℤ) (a : Arrival) (Ψ : SphereMap) (L : ℝ → ℂ) (δ : ℝ) (q : ℂ) (s t : ℝ) : Prop where
  pos : 0 < δ
  half : ∀ z ∈ tipped δ, fst a Ψ (pt z) ∈ half
  cont : ContinuousOn (Fz u k a Ψ) (tipped δ)
  off : ∀ z ∈ halfDisk δ, Fz u k a Ψ z ∉ range L ∧ Fz u k a Ψ z ∉ range (deck 1 ∘ L)
  right : ∀ x : ℝ, x ∈ Ioo 0 δ → Fz u k a Ψ x ∈ range L ∧ Fz u k a Ψ x ∉ range (deck 1 ∘ L)
  left : ∀ x : ℝ, x ∈ Ioo (-δ) 0 → Fz u k a Ψ x ∈ range (deck 1 ∘ L) ∧ Fz u k a Ψ x ∉ range L
  lim : Tendsto (pk ∘ Fz u k a Ψ) (𝓝[tipped δ] 0) (𝓝 q)
  tip : (Ψ (realPt a.seam) = pt 0 ∧ q = -1) ∨ (Ψ (realPt a.seam) ∈ IGBlueprint.half ∧ q = pk (lk u k (Ψ (realPt a.seam))))
  sI : s ∈ Icc (0 : ℝ) 1
  sq : lineArc L s = q
  tI : t ∈ Icc (0 : ℝ) 1
  tq : lineArc (deck 1 ∘ L) t = q
  next : ∃ s' ∈ Icc (0 : ℝ) 1, s < s' ∧ ∃ x ∈ Ioo 0 δ, lineArc L s' = pk (Fz u k a Ψ (x : ℝ))

/-- The real points near the source of the first copy. -/
def Near (a : Arrival) (δ : ℝ) : Prop := ∀ x : ℝ, x ≠ 0 → |x| < δ → ∃ v, Rm a 0 (realPt x) = realPt v ∧
  (0 < x → v ∈ Ioo a.seam (a.port .right)) ∧ (x < 0 → v ∈ Ioo (a.port .left) a.seam)

/-- **The half disc at the seam.** -/
theorem seam_disc (hu : u ∈ H) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hL : ProperLine L) (hb1 : b < 1) (Rr : Rn u k S L b κ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ico 0 b) (hs₂ : s₂ ∈ Ico 0 b) (e₁ : S.run s₁ = Ψ (realPt a.seam)) (e₂ : coverShift 1 (S.run s₂) = Ψ (realPt a.seam)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hN : Near a δ₀) : ∃ δ q s t, Dsc u k a Ψ L δ q s t := by
  have hL1 : ProperLine (deck 1 ∘ L) := N29_2.properLine_deck hL 1
  have hb : 0 < b := hs₁.1.trans_lt hs₁.2
  have hbI : b ∈ Ioc 0 b := ⟨hb, le_rfl⟩
  have I1 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁.1, hs₁.2.le.trans hb1.le⟩
  have I2 : s₂ ∈ Icc (0 : ℝ) 1 := ⟨hs₂.1, hs₂.2.le.trans hb1.le⟩
  set y := Ψ (realPt a.seam) with hy
  set Φ := fst a Ψ with hΦ
  have hS0 : S.run 0 = pt 0 := hS.start
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, S.run s ∈ IGBlueprint.half := fun s hs => hS.inner ⟨s, hs, rfl⟩
  have h0T : ∀ δ, (0 : ℂ) ∉ tipped δ := fun δ h => h.2 rfl
  have hcl : ∀ δ, ∀ z ∈ tipped δ, pt z ∈ closure IGBlueprint.half := fun δ z hz => N4_5.pt_mem_closure_half hz.1.1
  -- the real points
  have real : ∀ x : ℝ, x ≠ 0 → |x| < δ₀ → (0 < x → (∃ s ∈ Ioo s₁ 1, S.run s = Φ (pt x)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, coverShift 1 (S.run s) ≠ Φ (pt x)) ∧
      (x < 0 → (∃ s ∈ Ioo s₂ 1, coverShift 1 (S.run s) = Φ (pt x)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, S.run s ≠ Φ (pt x)) := fun x hx hxd => by
    obtain ⟨v, h1, h2, h3⟩ := hN x hx hxd
    have h4 : Φ (pt x) = Ψ (realPt v) := by show Ψ (Rm a 0 (realPt x)) = _; rw [h1]
    rw [h4]
    exact ⟨fun h => right_time hS hU I1 e₁ (h2 h), fun h => left_time hS hU I2 e₂ (h3 h)⟩
  have hhalf : ∀ z ∈ tipped δ₀, Φ (pt z) ∈ IGBlueprint.half := fun z hz => by
    rcases hz.1.1.eq_or_lt with h | h
    · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h.symm)
      have hx : z.re ≠ 0 := fun h' => hz.2 (by rw [hzr, h']; simp)
      have hr := real z.re hx ((Complex.abs_re_le_norm z).trans_lt hz.1.2)
      rw [hzr]
      rcases lt_or_gt_of_ne hx with h' | h'
      · obtain ⟨⟨s, hs, e⟩, -⟩ := hr.2 h'
        rw [← e]; exact (lk_shift (u := u) (k := k) (hin s ⟨hs₂.1.trans_lt hs.1, hs.2⟩)).1
      · obtain ⟨⟨s, hs, e⟩, -⟩ := hr.1 h'
        rw [← e]; exact hin s ⟨hs₁.1.trans_lt hs.1, hs.2⟩
    · exact fst_half hS hU h
  have hΦc : ContinuousOn (fun z : ℂ => Φ (pt z)) {z | 0 ≤ z.im} := (fst_cont hS hU).comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
  have hΦ0 : Φ (pt 0) = y := fst_zero (Ψ := Ψ) hS
  have hlimΦ : Tendsto (fun z : ℂ => Φ (pt z)) (𝓝[tipped δ₀] 0) (𝓝 y) := by
    have h1 : Tendsto (fun z : ℂ => Φ (pt z)) (𝓝[{z | 0 ≤ z.im}] 0) (𝓝 (Φ (pt 0))) := hΦc 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
    rw [hΦ0] at h1
    exact h1.mono_left (nhdsWithin_mono _ fun z hz => hz.1.1)
  have hcont : ContinuousOn (Fz u k a Ψ) (tipped δ₀) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := lk u k) (f := fun z : ℂ => Φ (pt z)) (lk_cont hu (hhalf z hz)) ((hΦc z hz.1.1).mono fun w hw => hw.1.1)
  -- the tip
  obtain ⟨q, s, t, htip, hq, hs, hsq, ht, htq, hsb, htb, hnext⟩ : ∃ q s t, ((y = pt 0 ∧ q = -1) ∨ (y ∈ IGBlueprint.half ∧ q = pk (lk u k y))) ∧ Tendsto (pk ∘ Fz u k a Ψ) (𝓝[tipped δ₀] 0) (𝓝 q) ∧ s ∈ Icc (0 : ℝ) 1 ∧ lineArc L s = q ∧
      t ∈ Icc (0 : ℝ) 1 ∧ lineArc (deck 1 ∘ L) t = q ∧ s < il (κ b) ∧ t < il (κ b) ∧ ∀ r ∈ Ioc s₁ b, s < il (κ r) := by
    rcases seam_ends' hS hU with h | h
    · have z1 : s₁ = 0 := hS.simple I1 ⟨le_rfl, zero_le_one⟩ (by rw [hS0, e₁]; exact h)
      refine ⟨-1, 0, 0, Or.inl ⟨h, rfl⟩, ?_, ⟨le_rfl, zero_le_one⟩, N29_5Fin.lineArc_zero, ⟨le_rfl, zero_le_one⟩, N29_5Fin.lineArc_zero, (il_mem _).1, (il_mem _).1, fun r _ => (il_mem _).1⟩
      refine N29_5Fin.tendsto_pk_left (tendsto_atBot.2 fun B => ?_)
      obtain ⟨ε, hε, h1⟩ := lg_small hu B
      have h2 : Tendsto (fun z : ℂ => a.stem.hydroChart (Rm a 0 (pt z))) (𝓝[tipped δ₀] 0) (𝓝 (pt (ctr u))) := by
        have h3 : ContinuousOn (fun z : ℂ => a.stem.hydroChart (Rm a 0 (pt z))) {z | 0 ≤ z.im} :=
          hS.slit.contF.comp ((Rm_mob (gap_ne (i := 0) hS.slit.mid)).cont.comp OnePoint.continuous_coe).continuousOn
            fun z hz => (Rm_mob (gap_ne hS.slit.mid)).closed (N4_5.pt_mem_closure_half hz)
        have h4 := h3 0 (show (0 : ℝ) ≤ (0 : ℂ).im by simp)
        have h5 : a.stem.hydroChart (Rm a 0 (pt 0)) = pt (ctr u) := by
          rw [Rm_zero fun _ => gap_ne hS.slit.mid, show srcV a 0 = a.seam from ite_eq_left rfl, ← hU.cover (real_cl _)]
          show coverOut u y = _
          rw [show y = pt 0 from h, N69_4Fin.cov_ctr hu]
        change Tendsto _ _ (𝓝 (a.stem.hydroChart (Rm a 0 (pt 0)))) at h4
        rw [h5] at h4
        exact h4.mono_left (nhdsWithin_mono _ fun z hz => hz.1.1)
      have h6 : pt '' ball (ctr u) ε ∈ 𝓝 (pt (ctr u)) := OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds _ hε)
      filter_upwards [h2 h6, self_mem_nhdsWithin] with z hz hzT
      have h7 := half_pt (hhalf z hzT)
      have h8 := h1 _ h7.1 (by
        rw [← h7.2]
        show coverOut u (Ψ (Rm a 0 (pt z))) ∈ _
        rw [show coverOut u (Ψ _) = _ from hU.cover ((Rm_mob (gap_ne hS.slit.mid)).closed (hcl _ z hzT))]; exact hz)
      show (deck k _).re ≤ B
      rw [show (deck k (N69_1Fin.lg u (value (Φ (pt z))))).re = (N69_1Fin.lg u (value (Φ (pt z)))).re by simp [deck]]
      exact h8.le
    · have p1 : 0 < s₁ := hs₁.1.lt_of_ne fun h' => N57_2Fin.half_ne h (by show y = pt 0; rw [← e₁, ← h', hS0])
      have h2 : S.run s₂ ∈ IGBlueprint.half := lk_back (by rw [e₂]; exact h)
      have p2 : 0 < s₂ := hs₂.1.lt_of_ne fun h' => N57_2Fin.half_ne h2 (by rw [← h', hS0])
      have m1 : s₁ ∈ Ioc 0 b := ⟨p1, hs₁.2.le⟩
      have m2 : s₂ ∈ Ioc 0 b := ⟨p2, hs₂.2.le⟩
      refine ⟨pk (lk u k y), il (κ s₁), il (κ s₂), Or.inr ⟨h, rfl⟩, ?_, Ioo_subset_Icc_self (il_mem _), ?_, Ioo_subset_Icc_self (il_mem _), ?_,
        il_mono (Rr.mono m1 hbI hs₁.2), il_mono (Rr.mono m2 hbI hs₂.2), fun r hr => il_mono (Rr.mono m1 ⟨p1.trans hr.1, hr.2⟩ hr.1)⟩
      · exact (N29_5Fin.continuous_pk.tendsto _).comp ((lk_cont hu h).tendsto.comp hlimΦ)
      · rw [arc_il, ← Rr.eq _ m1, e₁]
      · rw [arc_il, Function.comp_apply, ← Rr.eq _ m2, ← (lk_shift h2).2, e₂]
  -- the localization
  have hAc : ∀ {f : ℝ → ℂ}, ProperLine f → ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → r < il (κ b) → (lineArc f '' Icc (il (κ b)) 1)ᶜ ∈ 𝓝 (lineArc f r) := fun {f} hf {r} hr hrb => by
    have hsub : Icc (il (κ b)) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (il_mem _).1.le
    refine ((isCompact_Icc.image_of_continuousOn ((N29_5Fin.lineArc_continuousOn hf).mono hsub)).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨w, hw, e⟩
    rw [N29_5Fin.lineArc_injOn hf (hsub hw) hr e] at hw
    exact absurd hw.1 (not_le.2 hrb)
  obtain ⟨U₁, hU₁, near₁⟩ := N69_1Fin.near_time (X := S) (p := S.run s₁) (s := s₁) (fun t ht e => hS.simple ht I1 e) (sub_pos.2 hs₁.2)
  obtain ⟨U₂, hU₂, near₂⟩ := N69_1Fin.near_time (X := S) (p := S.run s₂) (s := s₂) (fun t ht e => hS.simple ht I2 e) (sub_pos.2 hs₂.2)
  have hU₂' : coverShift 1 '' U₂ ∈ 𝓝 y := by
    rw [← e₂]; exact (mob_shift 1).homeo.isOpenMap.image_mem_nhds hU₂
  rw [e₁] at hU₁
  have hev := ((hq.eventually_mem (hsq ▸ hAc hL hs hsb)).and (hq.eventually_mem (htq ▸ hAc hL1 ht htb))).and ((hlimΦ.eventually_mem hU₁).and (hlimΦ.eventually_mem hU₂'))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ := min δ₀ δ₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hδ₁
  have hsubT : tipped δ ⊆ tipped δ₀ := fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_le (min_le_left _ _)⟩, hz.2⟩
  have good : ∀ z ∈ tipped δ, ((pk (Fz u k a Ψ z) ∈ (lineArc L '' Icc (il (κ b)) 1)ᶜ ∧ pk (Fz u k a Ψ z) ∈ (lineArc (deck 1 ∘ L) '' Icc (il (κ b)) 1)ᶜ) ∧
      Φ (pt z) ∈ U₁ ∧ Φ (pt z) ∈ coverShift 1 '' U₂) := fun z hz =>
    hball ⟨mem_ball_zero_iff.2 (hz.1.2.trans_le (min_le_right _ _)), hsubT hz⟩
  have on₁ : ∀ z ∈ tipped δ, Fz u k a Ψ z ∈ range L → ∃ s ∈ Ioc 0 b, Φ (pt z) = S.run s := fun z hz ⟨r, hr⟩ => by
    have h1 : r < κ b := by
      by_contra hc
      exact (good z hz).1.1 ⟨il r, ⟨il_mono.monotone (not_lt.1 hc), (il_mem r).2.le⟩, by rw [arc_il, hr]⟩
    obtain ⟨s', hs', rfl⟩ := Rr.surj r h1.le
    exact ⟨s', hs', lk_inj hu (hhalf z (hsubT hz)) (Rr.half s' hs') (hr.symm.trans (Rr.eq s' hs').symm)⟩
  have on₂ : ∀ z ∈ tipped δ, Fz u k a Ψ z ∈ range (deck 1 ∘ L) → ∃ s ∈ Ioc 0 b, Φ (pt z) = coverShift 1 (S.run s) := fun z hz ⟨r, hr⟩ => by
    have h1 : r < κ b := by
      by_contra hc
      exact (good z hz).1.2 ⟨il r, ⟨il_mono.monotone (not_lt.1 hc), (il_mem r).2.le⟩, by rw [arc_il, hr]⟩
    obtain ⟨s', hs', rfl⟩ := Rr.surj r h1.le
    obtain ⟨h2, h3⟩ := lk_shift (u := u) (k := k) (Rr.half s' hs')
    exact ⟨s', hs', lk_inj hu (hhalf z (hsubT hz)) h2 (by rw [h3, Rr.eq s' hs']; exact hr.symm)⟩
  have toI : ∀ {s' : ℝ}, s' ∈ Ioc 0 b → s' ∈ Icc (0 : ℝ) 1 := fun h => ⟨h.1.le, h.2.trans hb1.le⟩
  have rt : ∀ x : ℝ, x ∈ Ioo 0 δ → ∃ s' ∈ Ioc s₁ b, S.run s' = Φ (pt x) := fun x hx => by
    have hxT := real_tipped hx.1.ne' (show |x| < δ by rw [abs_of_pos hx.1]; exact hx.2)
    obtain ⟨⟨s', hs', e⟩, -⟩ := (real x hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2.trans_le (min_le_left _ _))).1 hx.1
    have h1 := near₁ s' ⟨hs₁.1.trans hs'.1.le, hs'.2.le⟩ (by rw [e]; exact (good _ hxT).2.1)
    exact ⟨s', ⟨hs'.1, by linarith [(abs_lt.1 h1).2]⟩, e⟩
  have lf : ∀ x : ℝ, x ∈ Ioo (-δ) 0 → ∃ s' ∈ Ioc s₂ b, coverShift 1 (S.run s') = Φ (pt x) := fun x hx => by
    have hxT := real_tipped hx.2.ne (show |x| < δ by rw [abs_of_neg hx.2]; linarith [hx.1])
    obtain ⟨⟨s', hs', e⟩, -⟩ := (real x hx.2.ne (by rw [abs_of_neg hx.2]; linarith [hx.1, min_le_left δ₀ δ₁])).2 hx.2
    obtain ⟨w, hw, e'⟩ := (good _ hxT).2.2
    have h1 := near₂ s' ⟨hs₂.1.trans hs'.1.le, hs'.2.le⟩ (by rw [N59_2Fin.shift_inj 1 (e.trans e'.symm)]; exact hw)
    exact ⟨s', ⟨hs'.1, by linarith [(abs_lt.1 h1).2]⟩, e⟩
  refine ⟨δ, q, s, t, hδ0, fun z hz => hhalf z (hsubT hz), hcont.mono hsubT, fun z hz => ⟨fun h => ?_, fun h => ?_⟩, fun x hx => ⟨?_, fun h => ?_⟩,
    fun x hx => ⟨?_, fun h => ?_⟩, hq.mono_left (nhdsWithin_mono _ hsubT), htip, hs, hsq, ht, htq, ?_⟩
  · obtain ⟨s', hs', e⟩ := on₁ z (half_tipped δ hz) h
    exact fst_off hS hU hu hz.1 (toI hs') (congrArg _ e)
  · obtain ⟨s', hs', e⟩ := on₂ z (half_tipped δ hz) h
    exact fst_off hS hU hu hz.1 (toI hs') ((congrArg _ e).trans (coverOut_shift u 1 _))
  · obtain ⟨s', hs', e⟩ := rt x hx
    exact ⟨κ s', by rw [← Rr.eq s' ⟨hs₁.1.trans_lt hs'.1, hs'.2⟩, e]; rfl⟩
  · obtain ⟨s', hs', e⟩ := on₂ x (real_tipped hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2)) h
    exact ((real x hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2.trans_le (min_le_left _ _))).1 hx.1).2 s' (toI hs') e.symm
  · obtain ⟨s', hs', e⟩ := lf x hx
    have h1 : s' ∈ Ioc 0 b := ⟨hs₂.1.trans_lt hs'.1, hs'.2⟩
    exact ⟨κ s', by rw [Function.comp_apply, ← Rr.eq s' h1, ← (lk_shift (Rr.half s' h1)).2, e]; rfl⟩
  · obtain ⟨s', hs', e⟩ := on₁ x (real_tipped hx.2.ne (by rw [abs_of_neg hx.2]; linarith [hx.1])) h
    exact ((real x hx.2.ne (by rw [abs_of_neg hx.2]; linarith [hx.1, min_le_left δ₀ δ₁])).2 hx.2).2 s' (toI hs') e.symm
  · obtain ⟨s', hs', e⟩ := rt (δ / 2) ⟨by linarith, by linarith⟩
    exact ⟨il (κ s'), Ioo_subset_Icc_self (il_mem _), hnext s' hs', δ / 2, ⟨by linarith, by linarith⟩, by
      rw [arc_il, ← Rr.eq s' ⟨hs₁.1.trans_lt hs'.1, hs'.2⟩, e]; rfl⟩

end IGBlueprint.Lib.N69_2Fin
