import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DkfNstA
import IGBlueprint.Lib.N79_1Dkr01
import IGBlueprint.Lib.N79_1Dkr02
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr05

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 6556 to 6956. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from Line1.lean -/
section

section Part_FullFromStopped

section RemainderPart
set_option autoImplicit false

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical
set_option autoImplicit false

/-! 79.1, `Transport` in the form of ig-max (`ig-Q-groupL.md` section 2), from named pieces (igx-s2, 23 Dec).
`GrowSome`   some measurable growth exists at level `s`. Supplier: piece `Grow` (s3, x1) and Measurability (c3).
`Fiber`      under `K J` the field grows `I` to `J` itself. PROVED below.
`Order`      two levels `u < s` are two times `T < T'` on one stopped line. PROVED below from `Nested` and
             `DrivenLines` (s4), with `modulus_falls` of GrowthEdgeRoot.
`Remainder`  (a), LOCALITY. NO SUPPLIER: what is left of the line of `I` after the stub of `J` is a line of `J`
             in the restricted field. The line may be followed a little further than asked: where it touches
             the stub it ends on the left edge of `J`, and `lineBefore` wants an end inside the strip.
`GrowGrow`   (c), deterministic: a growth of a growth is a growth. Supplier: s2 (boundary values of the maps).
`CrossCarries` (b), the first half. Supplier: s2; needs (a) for the full lines and, after a collision, the piece
             of the second line in the closed pocket. Not split yet. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
set_option autoImplicit false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! The proof of `FullFromStopped`. Nothing above this line is changed. -/
section FullStoppedProof

noncomputable section

namespace IGBlueprint.FullStopped
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Transport IGBlueprint.Root79Remainder
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open scoped NNReal ENNReal Real Classical

/-! ### Curves drawn by injective paths -/
theorem drawn {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hi : InjOn F (Icc 0 1)) :
    ∃ φ, Clocked F φ ∧ StrictMonoOn φ (Icc 0 1) := by
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  refine ⟨φ, hφ, hφ.strict fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun c => ?_⟩⟩
  exact hab.ne' (hi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ c)

theorem part_at {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (Curve.ofFun F).part (φ a) (φ b) = Curve.ofFun fun s => F (a + (b - a) * s) :=
  IGBlueprint.Lib.N47_2Fin.part_of (d := Curve.ofFun F) (G := F) (σ := φ) hab
    (h.toClk.cont.mono (Icc_subset_Icc ha hb)) (h.mono.mono (Icc_subset_Icc ha hb))
    (fun t ht => h.run t (Icc_subset_Icc ha hb ht))

/-- a line with all its initial parts following the field follows it -/
theorem follows_of_parts (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (H : Curve)
    (hp : ∀ u₀ < (1 : ℝ), ∃ u ∈ Ioo u₀ 1, I.follows p h s (H.part 0 u)) : I.follows p h s H := by
  have get : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ u ∈ Ioo (0 : ℝ) 1, t < u ∧ I.follows p h s (H.part 0 u) ∧
      (H.part 0 u).run (t / u) = H.run t := by
    intro t h0 h1
    obtain ⟨u, hu, hf⟩ := hp (max t (1 / 2)) (max_lt h1 (by norm_num))
    have tu : t < u := (le_max_left _ _).trans_lt hu.1
    have u0 : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ((le_max_right _ _).trans hu.1.le)
    refine ⟨u, ⟨u0, hu.2⟩, tu, hf, ?_⟩
    have ht' : t / u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h0 u0.le, (div_le_one u0).2 tu.le⟩
    rw [IGBlueprint.Lib.N27_1.CurveSplit.run_part0 H ⟨u0.le, hu.2.le⟩ ht', mul_div_cancel₀ _ u0.ne']
  constructor
  · intro t ht hs
    obtain ⟨u, hu, tu, hf, run⟩ := get t ht.1.le ht.2
    have ht' : t / u ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hu.1, (div_lt_one hu.1).2 tu⟩
    obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, hzV, hU, ha, hat, htb, hb1, hsub⟩ :=
      hf.1 (t / u) ht' (by rw [run]; exact hs)
    rw [lt_div_iff₀ hu.1] at hat
    rw [div_lt_iff₀ hu.1] at htb
    have ab : a ≤ b := by
      by_contra c'
      have := mul_le_mul_of_nonneg_right (not_le.1 c').le hu.1.le
      linarith
    rw [part_of_prefix H ⟨hu.1.le, hu.2.le⟩ ha.le ab hb1.le] at hsub
    refine ⟨c, z, δ, η, ε, u * a, u * b, hc, hz, h1, h2, h3, hzV, hU, mul_pos hu.1 ha, by linarith,
      by linarith, ?_, hsub⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_right hu.1.le hb1.le) hu.2
  · intro t ht hs
    obtain ⟨u, hu, tu, hf, run⟩ := get t ht.1 ht.2
    have ht' : t / u ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg ht.1 hu.1.le, (div_lt_one hu.1).2 tu⟩
    obtain ⟨c, ε, y, a, b, hε, h2ε, hy, hcase, hready, htb, hb1, hsub⟩ :=
      hf.2 (t / u) ht' (by rw [run]; exact hs)
    rw [div_lt_iff₀ hu.1] at htb
    have ha : 0 ≤ a ∧ a * u ≤ t := by
      rcases hcase with ⟨e, ea, -⟩ | ⟨h1, h2, -⟩
      · rw [ea, zero_mul]; exact ⟨le_rfl, ht.1⟩
      · rw [lt_div_iff₀ hu.1] at h2; exact ⟨h1.le, h2.le⟩
    have ab : a ≤ b := by
      by_contra c'
      have := mul_le_mul_of_nonneg_right (not_le.1 c').le hu.1.le
      linarith [ha.2]
    rw [part_of_prefix H ⟨hu.1.le, hu.2.le⟩ ha.1 ab hb1.le] at hsub
    refine ⟨c, ε, y, u * a, u * b, hε, h2ε, hy, ?_, hready, by linarith,
      lt_of_le_of_lt (mul_le_of_le_one_right hu.1.le hb1.le) hu.2, hsub⟩
    rcases hcase with ⟨e, ea, ey⟩ | ⟨h1, h2, h3⟩
    · have : t = 0 := by
        rcases div_eq_zero_iff.1 e with e | e
        · exact e
        · exact absurd e hu.1.ne'
      exact Or.inl ⟨this, by rw [ea, mul_zero], ey⟩
    · rw [lt_div_iff₀ hu.1] at h2
      exact Or.inr ⟨mul_pos hu.1 h1, by linarith, h3⟩

/-! ### The strip coordinate of a line -/
theorem coord (J : AnnularCut) (hJ : J.marked) (B : Curve) (hBt : B.trace ⊆ J.strip ∪ J.base) :
    (∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t)) ∧ (value (B.run t)).re ∈ Ico 0 J.modulus) ∧
      ContinuousOn (fun t => value (B.run t)) (Icc 0 1) := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have at_ : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t)) ∧ (value (B.run t)).re ∈ Ico 0 J.modulus := by
    intro t ht
    rcases hBt ⟨t, ht, rfl⟩ with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · rw [← e, IGBlueprint.Lib.N79_2.value_pt]; exact ⟨rfl, Ioo_subset_Ico_self hw⟩
    · rw [← e, IGBlueprint.Lib.N79_2.value_pt]
      have e0 : w.re = 0 := hw
      exact ⟨rfl, by rw [e0]; exact ⟨le_rfl, hm⟩⟩
  refine ⟨at_, value_cont.comp (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn fun t ht => ?_⟩
  exact ⟨_, (at_ t ht).1.symm⟩

theorem phys_eq (J : AnnularCut) (hJ : J.marked) (B : Curve) (hBt : B.trace ⊆ J.strip ∪ J.base) :
    phys J B = Curve.ofFun fun t => J.logPoint (value (B.run t)) := by
  have h := IGBlueprint.Lib.N47_2Fin.map_ofFun (F := B.run) (Φ := J.logPoint ∘ value)
    (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn (chart_line J hJ B hBt)
  rw [IGBlueprint.Lib.N62_7Fin.ofFun_run] at h
  exact h

/-- two points of the open strip with one image differ by a period -/
theorem same_point (I : AnnularCut) (hI : I.marked) {w w' : ℂ} (hw : w ∈ I.openStrip) (hw' : w' ∈ I.openStrip)
    (h : I.logPoint w = I.logPoint w') : ∃ n : ℤ, w' = w + n * ((2 * π : ℂ) * Complex.I) := by
  obtain ⟨n, hn⟩ := ((IGBlueprint.QGrow.strip_facts I hI).inj w hw w' hw').1 (by rw [h])
  exact ⟨n, hn⟩

/-- a continuous path of the open strip with one image is constant -/
theorem path_const (I : AnnularCut) (hI : I.marked) {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Icc a b)) (hm : ∀ t ∈ Icc a b, g t ∈ I.openStrip)
    (he : ∀ t ∈ Icc a b, I.logPoint (g t) = I.logPoint (g a)) : g b = g a := by
  set τ : ℂ := (2 * π : ℂ) * Complex.I with hτ
  have τ0 : τ ≠ 0 := Complex.two_pi_I_ne_zero
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have int : ∀ t ∈ Icc a b, ∃ n : ℤ, ((g t - g a) / τ).re = n ∧ g t = g a + n * τ := by
    intro t ht
    obtain ⟨n, hn⟩ := same_point I hI (hm a ha) (hm t ht) (he t ht).symm
    refine ⟨n, ?_, hn⟩
    rw [hn, ← hτ, add_sub_cancel_left, mul_div_cancel_right₀ _ τ0, Complex.intCast_re]
  have h := int_const (g := fun t => ((g t - g a) / τ).re) isPreconnected_Icc
    (Complex.continuous_re.comp_continuousOn ((hg.sub continuousOn_const).div_const _))
    (fun t ht => by obtain ⟨n, hn, -⟩ := int t ht; exact ⟨n, hn⟩) b hb a ha
  obtain ⟨n, hn, e⟩ := int b hb
  rw [hn, sub_self, zero_div, Complex.zero_re] at h
  have : n = 0 := by exact_mod_cast h
  rw [e, this, Int.cast_zero, zero_mul, add_zero]

/-- an injective path with one image does not lie on the left edge -/
theorem not_on_edge (I : AnnularCut) (hI : I.marked) {a b : ℝ} (hab : a < b) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b)) (h0 : ∀ t ∈ Icc a b, (g t).re = 0) (q : Sph)
    (he : ∀ t ∈ Icc a b, I.logPoint (g t) = q) : False := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sI := IGBlueprint.QGrow.strip_facts I hI
  set f : ℝ → ℝ := fun t => (g t).im with hf
  have fc : ContinuousOn f (Icc a b) := Complex.continuous_im.comp_continuousOn hg
  have eg : ∀ t ∈ Icc a b, g t = (f t : ℂ) * Complex.I := by
    intro t ht
    apply Complex.ext <;> simp [hf, h0 t ht]
  have fi : InjOn f (Icc a b) := by
    intro x hx y hy e
    exact hi hx hy (by rw [eg x hx, eg y hy, e])
  obtain ⟨u, v, uv, himg⟩ : ∃ u v : ℝ, u < v ∧ ∀ y ∈ Icc u v, ∃ t ∈ Icc a b, f t = y := by
    have ne : f a ≠ f b := fun e => hab.ne (fi ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ e)
    refine ⟨min (f a) (f b), max (f a) (f b), min_lt_max.2 ne, fun y hy => ?_⟩
    have := intermediate_value_uIcc (a := a) (b := b) (f := f) (by rwa [uIcc_of_le hab.le])
      (show y ∈ uIcc (f a) (f b) from hy)
    rwa [uIcc_of_le hab.le] at this
  set y0 := (u + v) / 2 with hy0
  set δ := (v - u) / 4 with hδd
  have hδ : 0 < δ := by rw [hδd]; linarith
  set δ0 := min δ (I.modulus / 2) with hδ0d
  have hδ0 : 0 < δ0 := lt_min hδ (by linarith)
  have hδ0m : δ0 < I.modulus := (min_le_right _ _).trans_lt (by linarith)
  set box : Set ℂ := Ioo 0 δ0 ×ℂ Ioo (y0 - δ0) (y0 + δ0) with hbox
  set cbox : Set ℂ := Icc 0 δ0 ×ℂ Icc (y0 - δ0) (y0 + δ0) with hcbox
  have cbc : IsCompact cbox := isCompact_Icc.reProdIm isCompact_Icc
  set Φ : ℂ → ℂ := fun w => value (I.logPoint w) with hΦ
  have cΦ : ContinuousOn Φ cbox := by
    refine value_cont.comp (sI.cont.mono fun w hw => ⟨hw.1.1, hw.1.2.trans hδ0m.le⟩) fun w hw => ?_
    have : I.logPoint w ≠ pole := sI.fin w ⟨hw.1.1, hw.1.2.trans_lt hδ0m⟩
    exact OnePoint.ne_infty_iff_exists.1 this
  have sub : box ⊆ cbox := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  obtain ⟨M, hM⟩ := cbc.exists_bound_of_continuousOn cΦ
  have edge : ∀ y ∈ Ioo (y0 - δ0) (y0 + δ0), Tendsto Φ (𝓝[box] ((y : ℂ) * Complex.I)) (𝓝 (value q)) := by
    intro y hy
    have hyc : ((y : ℂ) * Complex.I) ∈ cbox := by
      refine ⟨?_, ?_⟩
      · show ((y : ℂ) * Complex.I).re ∈ Icc 0 δ0
        simp [hδ0.le]
      · show ((y : ℂ) * Complex.I).im ∈ Icc (y0 - δ0) (y0 + δ0)
        simpa using Ioo_subset_Icc_self hy
    have hyuv : y ∈ Icc u v := by
      have d : δ0 ≤ δ := min_le_left _ _
      constructor <;> (rw [hy0, hδd] at *; linarith [hy.1, hy.2])
    obtain ⟨t, ht, ety⟩ := himg y hyuv
    have val : Φ ((y : ℂ) * Complex.I) = value q := by
      show value (I.logPoint _) = value q
      rw [← ety, ← eg t ht, he t ht]
    rw [← val]
    exact (cΦ _ hyc).mono_left (nhdsWithin_mono _ sub)
  have bd : ∀ w ∈ box, ‖Φ w‖ ≤ M := fun w hw => hM w (sub hw)
  have dd : DifferentiableOn ℂ Φ box := sI.diff.mono fun w hw => ⟨hw.1.1, hw.1.2.trans hδ0m⟩
  obtain ⟨z, hz, hev⟩ := IGBlueprint.Lib.N79_1RingEdge.const_of_edge hδ0 dd bd edge
  have zO : z ∈ I.openStrip := ⟨hz.1.1, hz.1.2.trans hδ0m⟩
  have t0 : Tendsto (fun x : ℝ => z + x) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun x : ℝ => z + x) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).tendsto 0
    rw [Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have oS : IsOpen I.openStrip := IGBlueprint.Lib.N79_1RingEdge.isOpen_strip I.modulus
  have ev : ∀ᶠ x : ℝ in 𝓝[>] 0, Φ (z + x) = value q ∧ z + x ∈ I.openStrip ∧ 0 < x :=
    (t0.eventually hev).and ((t0.eventually (oS.mem_nhds zO)).and self_mem_nhdsWithin)
  obtain ⟨x, hx1, hx2, hx3⟩ := ev.exists
  have hzz : Φ z = value q := hev.self_of_nhds
  obtain ⟨n, hn⟩ := (sI.inj z zO (z + x) hx2).1 (hzz.trans hx1.symm)
  have := congrArg Complex.re hn
  have e : (n * IGBlueprint.Lib.N79_1RingEdge.τ : ℂ).re = 0 := by
    unfold IGBlueprint.Lib.N79_1RingEdge.τ; simp
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, e] at this
  linarith

/-! ### A line of `J` read in the strip of `I` -/
/-- a simple line of `J` with thin base whose image is drawn by an injective path `G` of the strip of `I`: the path is
the reading of the line, at a strictly increasing change of clock -/
theorem lift_line (I J : AnnularCut) (hI : I.marked) (hJ : J.marked) (Ψ : ℂ → ℂ)
    (hΨc : ContinuousOn Ψ {w : ℂ | w.re ∈ Ico 0 J.modulus}) (hΨm : ∀ w ∈ J.openStrip, Ψ w ∈ I.openStrip)
    (hΨl : ∀ w : ℂ, w.re ∈ Ico 0 J.modulus → I.logPoint (Ψ w) = J.logPoint w)
    (B : Curve) (hBs : B.Simple) (hBt : B.trace ⊆ J.strip ∪ J.base)
    (hthin : interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} = ∅)
    (G : ℝ → ℂ) (hGc : ContinuousOn G (Icc 0 1)) (hGi : InjOn G (Icc 0 1))
    (hGm : ∀ v ∈ Icc (0 : ℝ) 1, (G v).re ∈ Ico 0 I.modulus)
    (heq : phys J B = Curve.ofFun fun v => I.logPoint (G v)) (h0 : G 0 = Ψ (value B.start)) :
    ∃ k : ℝ → ℝ, Clk k ∧ StrictMonoOn k (Icc 0 1) ∧ ∀ v ∈ Icc (0 : ℝ) 1, G v = Ψ (value (B.run (k v))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hmJ : 0 < J.modulus := hJ.2.2.2.1
  have sI := IGBlueprint.QGrow.strip_facts I hI
  set b : ℝ → ℂ := fun t => value (B.run t) with hb
  obtain ⟨hco, bc⟩ := coord J hJ B hBt
  have inO : ∀ t ∈ Icc (0 : ℝ) 1, B.run t ∉ J.base → b t ∈ J.openStrip := by
    intro t ht h
    refine ⟨lt_of_le_of_ne (hco t ht).2.1 fun e => h ?_, (hco t ht).2.2⟩
    rw [(hco t ht).1]
    exact ⟨_, e.symm, rfl⟩
  set FB : ℝ → Sph := fun t => J.logPoint (b t) with hFB
  set FG : ℝ → Sph := fun v => I.logPoint (G v) with hFG
  have cFB : ContinuousOn FB (Icc 0 1) := by
    refine (IGBlueprint.QGrow.strip_facts J hJ).cont.comp bc fun t ht => ?_
    exact Ico_subset_Icc_self (hco t ht).2
  have cFG : ContinuousOn FG (Icc 0 1) := sI.cont.comp hGc fun v hv => Ico_subset_Icc_self (hGm v hv)
  have noint : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ c ∈ Icc x y, FB c ≠ FB x := by
    intro x y hx hxy hy
    by_contra con
    push Not at con
    obtain ⟨c, hc, hcb⟩ : ∃ c ∈ Ioo x y, B.run c ∉ J.base := by
      by_contra c'
      push Not at c'
      have : Ioo x y ⊆ interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} :=
        interior_maximal (fun t ht => ⟨⟨hx.trans ht.1.le, ht.2.le.trans hy⟩, c' t ht⟩) isOpen_Ioo
      rw [hthin] at this
      exact (nonempty_Ioo.2 hxy).ne_empty (subset_empty_iff.1 this)
    have c01 : c ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hc.1.le, hc.2.le.trans hy⟩
    have cO := inO c c01 hcb
    obtain ⟨d, hd, hdS⟩ : ∃ d, c < d ∧ ∀ t ∈ Icc c d, t ∈ Icc x y ∧ b t ∈ J.openStrip := by
      have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] c, b t ∈ J.openStrip :=
        (bc c c01).eventually ((IGBlueprint.Lib.N79_1RingEdge.isOpen_strip J.modulus).mem_nhds cO)
      obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 h1
      set d := min (c + ε / 2) y with hd
      have cd : c < d := lt_min (by linarith) hc.2
      refine ⟨d, cd, fun t ht => ?_⟩
      have tx : t ∈ Icc x y := ⟨hc.1.le.trans ht.1, ht.2.trans (min_le_right _ _)⟩
      refine ⟨tx, hs ⟨?_, ⟨hx.trans tx.1, tx.2.trans hy⟩⟩⟩
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      have := ht.2.trans (min_le_left _ _)
      linarith
    have sub : Icc c d ⊆ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨hx.trans (hdS t ht).1.1, (hdS t ht).1.2.trans hy⟩
    have e := path_const J hJ hd.le b (bc.mono sub) (fun t ht => (hdS t ht).2) (fun t ht => by
      show FB t = FB c
      rw [con t (hdS t ht).1, con c ⟨hc.1.le, hc.2.le⟩])
    have dm : d ∈ Icc (0 : ℝ) 1 := sub ⟨hd.le, le_rfl⟩
    refine hd.ne' (hBs dm c01 ?_)
    rw [(hco d dm).1, (hco c c01).1]
    exact congrArg pt e
  obtain ⟨φ, hφ⟩ := exists_clocked cFB
  obtain ⟨ψ, hψ⟩ := exists_clocked cFG
  have φs : StrictMonoOn φ (Icc 0 1) := hφ.strict noint
  set k : ℝ → ℝ := fun v => Function.invFunOn φ (Icc 0 1) (ψ v) with hk
  have kspec : ∀ v ∈ Icc (0 : ℝ) 1, k v ∈ Icc (0 : ℝ) 1 ∧ φ (k v) = ψ v := by
    intro v hv
    have h := hφ.surj (hψ.maps hv)
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have kk : Clk k := by
    refine ⟨fun v hv v' hv' h => ?_, fun v hv => (kspec v hv).1, fun t ht => ?_⟩
    · refine (φs.le_iff_le (kspec v hv).1 (kspec v' hv').1).1 ?_
      rw [(kspec v hv).2, (kspec v' hv').2]
      exact hψ.mono hv hv' h
    · obtain ⟨v, hv, e⟩ := hψ.surj (hφ.maps ht)
      exact ⟨v, hv, φs.injOn (kspec v hv).1 ht (by rw [(kspec v hv).2, e])⟩
  have curves : Curve.ofFun FB = Curve.ofFun FG := (phys_eq J hJ B hBt).symm.trans heq
  have FGk : ∀ v ∈ Icc (0 : ℝ) 1, FG v = FB (k v) := by
    intro v hv
    rw [← hψ.run v hv, ← hφ.run (k v) (kspec v hv).1, (kspec v hv).2, curves]
  set D : ℝ → ℂ := fun v => G v - Ψ (b (k v)) with hD
  have kc : ContinuousOn k (Icc 0 1) := kk.cont
  have cD : ContinuousOn D (Icc 0 1) := by
    refine hGc.sub (hΨc.comp (bc.comp kc fun v hv => (kspec v hv).1) fun v hv => ?_)
    exact (hco _ (kspec v hv).1).2
  set τ : ℂ := (2 * π : ℂ) * Complex.I with hτ
  have τ0 : τ ≠ 0 := Complex.two_pi_I_ne_zero
  set V : Set ℝ := {v | v ∈ Icc (0 : ℝ) 1 ∧ 0 < (b (k v)).re} with hV
  have onV : ∀ v ∈ V, ∃ n : ℤ, D v = n * τ := by
    rintro v ⟨hv, hpos⟩
    have bO : b (k v) ∈ J.openStrip := ⟨hpos, (hco _ (kspec v hv).1).2.2⟩
    have PO := hΨm _ bO
    have e : I.logPoint (Ψ (b (k v))) = I.logPoint (G v) := by
      rw [hΨl _ (hco _ (kspec v hv).1).2]
      exact (FGk v hv).symm
    have GO : G v ∈ I.openStrip := by
      refine ⟨lt_of_le_of_ne (hGm v hv).1 fun c => ?_, (hGm v hv).2⟩
      have h1 := sI.edge (G v) c.symm
      rw [← e] at h1
      exact IGBlueprint.RefRoot.region_off_stub I hI _ PO h1
    obtain ⟨n, hn⟩ := same_point I hI PO GO e
    exact ⟨n, by simp only [hD]; rw [hn, ← hτ, add_sub_cancel_left]⟩
  have dense : Icc (0 : ℝ) 1 ⊆ closure V := by
    intro v0 hv0
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    by_contra con
    push Not at con
    obtain ⟨x, y, xy, hxy⟩ : ∃ x y : ℝ, x < y ∧ ∀ v ∈ Icc x y, v ∈ Icc (0 : ℝ) 1 ∧ dist v0 v < ε := by
      refine ⟨max 0 (v0 - ε / 2), min 1 (v0 + ε / 2), ?_, fun v hv => ?_⟩
      · refine max_lt (lt_min one_pos (by linarith [hv0.1])) (lt_min (by linarith [hv0.2]) (by linarith))
      · have a1 := (le_max_left _ _).trans hv.1
        have a2 := (le_max_right _ _).trans hv.1
        have a3 := hv.2.trans (min_le_left _ _)
        have a4 := hv.2.trans (min_le_right _ _)
        refine ⟨⟨a1, a3⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    have zero : ∀ v ∈ Icc x y, (b (k v)).re = 0 ∧ B.run (k v) ∈ J.base := by
      intro v hv
      have h1 := hxy v hv
      have r0 : (b (k v)).re = 0 := by
        refine le_antisymm (not_lt.1 fun c => ?_) (hco _ (kspec v h1.1).1).2.1
        exact absurd (con v ⟨h1.1, c⟩) (not_le.2 h1.2)
      refine ⟨r0, ?_⟩
      rw [(hco _ (kspec v h1.1).1).1]
      exact ⟨_, r0, rfl⟩
    have sub : Icc x y ⊆ Icc (0 : ℝ) 1 := fun v hv => (hxy v hv).1
    have xm : x ∈ Icc x y := ⟨le_rfl, xy.le⟩
    have ym : y ∈ Icc x y := ⟨xy.le, le_rfl⟩
    have kxy : k x = k y := by
      refine le_antisymm (kk.mono (sub xm) (sub ym) xy.le) (not_lt.1 fun c => ?_)
      have : Ioo (k x) (k y) ⊆ interior {t ∈ Icc (0 : ℝ) 1 | B.run t ∈ J.base} := by
        refine interior_maximal (fun t ht => ?_) isOpen_Ioo
        obtain ⟨v, hv, e⟩ := intermediate_value_Icc xy.le (kc.mono sub) (Ioo_subset_Icc_self ht)
        rw [← e]
        exact ⟨(kspec v (sub hv)).1, (zero v hv).2⟩
      rw [hthin] at this
      exact (nonempty_Ioo.2 c).ne_empty (subset_empty_iff.1 this)
    have kcon : ∀ v ∈ Icc x y, k v = k x := by
      intro v hv
      exact le_antisymm (kxy ▸ kk.mono (sub hv) (sub ym) hv.2) (kk.mono (sub xm) (sub hv) hv.1)
    have same : ∀ v ∈ Icc x y, I.logPoint (G v) = FB (k x) := by
      intro v hv
      show FG v = FB (k x)
      rw [FGk v (sub hv), kcon v hv]
    by_cases c : ∃ v ∈ Icc x y, 0 < (G v).re
    · obtain ⟨v, hv, vpos⟩ := c
      obtain ⟨p, q, pq, hpq⟩ : ∃ p q : ℝ, p < q ∧ ∀ t ∈ Icc p q, t ∈ Icc x y ∧ 0 < (G t).re := by
        have h1 : ∀ᶠ t in 𝓝[Icc x y] v, 0 < (G t).re :=
          ((Complex.continuous_re.comp_continuousOn (hGc.mono sub)) v hv).eventually (lt_mem_nhds vpos)
        obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.1 h1
        refine ⟨max x (v - r / 2), min y (v + r / 2), ?_, fun t ht => ?_⟩
        · refine max_lt (lt_min xy (by linarith [hv.1])) (lt_min (by linarith [hv.2]) (by linarith))
        · have tx : t ∈ Icc x y := ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
          refine ⟨tx, hs ⟨?_, tx⟩⟩
          have a1 := (le_max_right _ _).trans ht.1
          have a2 := ht.2.trans (min_le_right _ _)
          rw [mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
      have s2 : Icc p q ⊆ Icc (0 : ℝ) 1 := fun t ht => sub (hpq t ht).1
      have pm : p ∈ Icc p q := ⟨le_rfl, pq.le⟩
      have qm : q ∈ Icc p q := ⟨pq.le, le_rfl⟩
      have e := path_const I hI pq.le G (hGc.mono s2)
        (fun t ht => ⟨(hpq t ht).2, (hGm t (s2 ht)).2⟩)
        (fun t ht => by rw [same t (hpq t ht).1, same p (hpq p pm).1])
      exact pq.ne' (hGi (s2 qm) (s2 pm) e)
    · push Not at c
      exact not_on_edge I hI xy G (hGc.mono sub) (hGi.mono sub)
        (fun t ht => le_antisymm (c t ht) (hGm t (sub ht)).1) _ same
  have closedZ : IsClosed (range fun n : ℤ => ((n : ℝ) : ℂ)) :=
    (Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real).isClosed_range
  have all : ∀ v ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, D v = n * τ := by
    set C : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun v => D v / τ) ⁻¹' (range fun n : ℤ => ((n : ℝ) : ℂ)) with hC
    have Cc : IsClosed C := (cD.div_const τ).preimage_isClosed_of_isClosed isClosed_Icc closedZ
    have VC : V ⊆ C := by
      intro v hv
      obtain ⟨n, hn⟩ := onV v hv
      refine ⟨hv.1, n, ?_⟩
      show ((n : ℝ) : ℂ) = D v / τ
      rw [hn, mul_div_cancel_right₀ _ τ0]; push_cast; rfl
    intro v hv
    obtain ⟨-, n, hn⟩ := closure_minimal VC Cc (dense hv)
    refine ⟨n, ?_⟩
    have : ((n : ℝ) : ℂ) = D v / τ := hn
    rw [eq_div_iff τ0] at this
    rw [← this]; push_cast; rfl
  have zero1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have D0 : D 0 = 0 := by
    have k0 : k 0 = 0 := kk.zero
    simp only [hD, k0]
    rw [h0, sub_eq_zero]
    rfl
  have Dz : ∀ v ∈ Icc (0 : ℝ) 1, D v = 0 := by
    intro v hv
    have val : ∀ x : ℝ, ∀ n : ℤ, D x = n * τ → (D x / τ).re = n := by
      intro x n hn
      rw [hn, mul_div_cancel_right₀ _ τ0, Complex.intCast_re]
    have h := int_const (g := fun x => (D x / τ).re) isPreconnected_Icc
      (Complex.continuous_re.comp_continuousOn (cD.div_const τ))
      (fun x hx => by obtain ⟨n, hn⟩ := all x hx; exact ⟨n, val x n hn⟩) v hv 0 zero1
    obtain ⟨n, hn⟩ := all v hv
    rw [val v n hn, D0, zero_div, Complex.zero_re] at h
    have : n = 0 := by exact_mod_cast h
    rw [hn, this, Int.cast_zero, zero_mul]
  have eqG : ∀ v ∈ Icc (0 : ℝ) 1, G v = Ψ (b (k v)) := fun v hv => sub_eq_zero.1 (Dz v hv)
  refine ⟨k, kk, fun x hx y hy h => ?_, eqG⟩
  refine lt_of_le_of_ne (kk.mono hx hy h.le) fun e => h.ne (hGi hx hy ?_)
  rw [eqG x hx, eqG y hy, e]

end IGBlueprint.FullStopped

end

end FullStoppedProof

end

end

end

end RemainderPart

end Part_FullFromStopped

end
