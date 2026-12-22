import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N28_2Fresh
import IGBlueprint.Lib.N28_2HitRun
import IGBlueprint.Lib.N27_5Capture
import IGBlueprint.Lib.N27_5BankPull
import IGBlueprint.Lib.N27_5_BankStep
import IGBlueprint.Lib.N27_5BankMain
import IGBlueprint.Lib.N29_2Reindex

/-! 28.2, prescribed: one configuration of disks, sheet and deck. Every seen
visit in it has a helper started from the prescribed list. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_5 IGBlueprint.Lib.N27_3

/-- Exponential lifts which agree once agree on a connected set. -/
theorem lift_eqOn {f g : ℝ → ℂ} {J : Set ℝ} (hJ : IsPreconnected J) (hf : ContinuousOn f J)
    (hg : ContinuousOn g J) (h : ∀ t ∈ J, Complex.exp (f t) = Complex.exp (g t))
    {s : ℝ} (hs : s ∈ J) (hfg : f s = g s) : EqOn f g J := by
  have hint : ∀ u ∈ J, ∃ n : ℤ, f u - g u = n * (2 * π * Complex.I) := fun u hu =>
    Complex.exp_eq_one_iff.1 (by
      rw [Complex.exp_sub, h u hu, div_self (Complex.exp_ne_zero _)])
  have him : ∀ u ∈ J, ∃ n : ℤ, (f u - g u).im = n * fullTurn := by
    intro u hu
    obtain ⟨n, hn⟩ := hint u hu
    refine ⟨n, ?_⟩
    rw [hn, show ((n : ℂ) * (2 * π * Complex.I)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_I_im, Complex.ofReal_re]
    rfl
  have hre : ∀ u ∈ J, (f u - g u).re = 0 := by
    intro u hu
    obtain ⟨n, hn⟩ := hint u hu
    rw [hn, show ((n : ℂ) * (2 * π * Complex.I)) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  intro t ht
  have him0 : (f t - g t).im = (f s - g s).im :=
    N29_1.connected_turn_constant hJ (d := fun u => (f u - g u).im)
      (Complex.continuous_im.comp_continuousOn (hf.sub hg)) him ht hs
  have h0 : f t - g t = 0 := by
    refine Complex.ext (by rw [hre t ht, Complex.zero_re]) ?_
    rw [him0, hfg, sub_self]
  exact sub_eq_zero.1 h0

/-- Moving there and back, with opposite constants, restricts. -/
theorem move_there_back {W D A : Window} {z : ℂ} {c : ℝ} (f : Fld W)
    (hA : ∀ w ∈ points A, w + z ∈ points D) (hD : ∀ w ∈ points D, w - z ∈ points W) :
    moveField A z (-c) (moveField D (-z) c f) = restrictField A f := by
  have hAW : A ≤ W := fun w hw => by
    have h := hD _ (hA w hw)
    rwa [add_sub_cancel_right] at h
  have hfm : MapsTo (fun w => w + -z) (points D) (points W) := fun w hw => by
    show w + -z ∈ points W
    rw [← sub_eq_add_neg]
    exact hD w hw
  unfold moveField
  rw [N4_6FieldCompose.pullAdd_comp (f := fun w => w + -z) (g := fun w => w + z)
    (differentiable_id.add_const _).differentiableOn
    (add_left_injective (-z)).injOn hfm continuousOn_const
    (differentiable_id.add_const _).differentiableOn (add_left_injective z).injOn
    (fun w hw => hA w hw) continuousOn_const f]
  have hid : ((fun w : ℂ => w + -z) ∘ fun w => w + z) = id := funext fun w => by simp
  rw [hid]
  refine ContinuousLinearMap.ext fun φ => ?_
  have hz : (fun _ : ℂ => c + -c) = fun _ => (0 : ℝ) := by simp
  have e := N27_1.Q025.Items.Transfer.pullAdd_id_apply (b := fun _ : ℂ => (0 : ℝ)) hAW
    continuousOn_const f φ
  have h0 : (∫ w, (0 : ℝ) * φ w) = 0 := by simp
  rw [h0, add_zero, ← N2_3R.restrictField_apply hAW] at e
  rw [← hz] at e
  exact e

/-- The sheet field on a window depends on the logarithm there only. -/
theorem sheet_field_congr {D : Window} {l l' : Sheet} (p : Seed) {U : Window} (h : Fld U)
    (ho : l.«over» D) (ho' : l'.«over» D) (he : EqOn l.log l'.log (points D)) :
    l.field D p h = l'.field D p h := by
  unfold Sheet.field
  rw [N4_1.regular_congr (V := D) (g := l.insertion p) (g' := l'.insertion p)
    ((continuousOn_insertion ho p).locallyIntegrableOn D.isOpen.measurableSet)
    ((continuousOn_insertion ho' p).locallyIntegrableOn D.isOpen.measurableSet)
    (fun w hw => by simp only [Sheet.insertion]; rw [he hw])]

/-- One configuration: nested disks, a sheet over the largest and a deck. -/
theorem visit_helper {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4)
    (hr : Sites p.q R) (hs : ShortHelpers p.q)
    {b : Background} (hfits : b.fits p) (P : Measure (Fld b.U × Ray)) (θ : ℝ)
    (hP : IsProbabilityMeasure P) (hlaw : P.map Prod.fst = b.law)
    (hS : RaySample b p P 0 θ Prod.fst Prod.snd)
    (z : ℕ → ℂ) (hz : denseList b.U z) (B : HelperTest) (hB : typicalHelper p.q B)
    (D E A W : Window) (hD : Disk D) (hE : Disk E) (hA : Disk A) (hW : Disk W)
    (hDE : insideCompactly D E) (hEA : insideCompactly E A) (hAW : insideCompactly A W)
    (hWU : insideCompactly W b.U) (l : Sheet) (hlz : l.z = 0) (hlo : l.«over» W) (j : ℤ) :
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U 0) x.2 s →
      N27_5.Visible R (restrictField D (l.field W p x.1)) (Passage.fromRay b.U 0 x.2 p θ j) s →
      l.marked b.U x.2 s j → Ray.atPoint b.U 0 x.2 s ∈ points D →
      helperAt x.1 x.2 p θ s j z B := by
  have hkf : flowing p.q := ⟨hp.1, hk⟩
  have hchi : chi p.q ≠ 0 := (chi_pos' hkf).ne'
  haveI := hP
  -- the windows
  have hsub : ∀ {V V' : Window}, insideCompactly V V' → V ≤ V' := fun h w hw =>
    h.2 (subset_closure hw)
  have htr : ∀ {V V' V'' : Window}, insideCompactly V V' → insideCompactly V' V'' →
      insideCompactly V V'' := fun h h' => ⟨h.1, h.2.trans (subset_closure.trans h'.2)⟩
  have hDA : insideCompactly D A := htr hDE hEA
  have hAU : insideCompactly A b.U := htr hAW hWU
  have hDlE : D ≤ E := hsub hDE
  have hElA : E ≤ A := hsub hEA
  have hAlW : A ≤ W := hsub hAW
  have hDlW : D ≤ W := (hsub hDA).trans hAlW
  have hElW : E ≤ W := hElA.trans hAlW
  have hUa : ∀ {V : Window}, Disk V → LQGMetric.ZBAdmissible V := by
    rintro V ⟨w₀, ρ, -, hball⟩
    exact LQGMetric.zbAdmissible_of_isBounded
      (show Bornology.IsBounded (points V) by rw [hball]; exact Metric.isBounded_ball)
  have hconn : ∀ {V : Window}, Disk V → IsConnected (points V) := by
    rintro V ⟨w₀, ρ, hρ, hball⟩
    rw [hball]
    exact (convex_ball w₀ ρ).isConnected (nonempty_ball.2 hρ)
  have hGA : Greenian A := ⟨(hconn hA).nonempty, hUa hA⟩
  haveI : IsProbabilityMeasure (diskLaw0 A) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (hUa hA) (locallyIntegrableOn_const 0)
  -- the view
  set d : View (Fld b.U × Ray) := ⟨b, p, l, θ, Prod.fst, Prod.snd⟩ with hddef
  have hd : d.valid P p.q W := by
    refine ⟨hp, rfl, hfits, ⟨measurable_fst.aemeasurable, hlaw⟩, ?_, hsub hWU, hlo⟩
    show RaySample b p P l.z θ Prod.fst Prod.snd
    rw [hlz]
    exact hS
  have hline : ∀ x : Fld b.U × Ray, d.line x j = Passage.fromRay b.U 0 x.2 p θ j := by
    intro x
    show Passage.fromRay b.U l.z x.2 p θ j = _
    rw [hlz]
  -- the two lists
  obtain ⟨wD, hwD, -, -, hlist⟩ := fixList hkf hr P hP W D A hD hA hDA hAW d hd j
  obtain ⟨-, -, hRm, hac, -⟩ := fixList hkf hr P hP W E A hE hA hEA hAW d hd j
  have hAUs : points A ⊆ points b.U := subset_closure.trans hAU.2
  have hAo : IsOpen (points A) := A.isOpen
  set S : Set ℂ := range z ∩ points A with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨w, hw⟩ := (hconn hA).nonempty
    have hcl : w ∈ closure (points A ∩ range z) :=
      hAo.inter_closure ⟨hw, hz.2 (hAUs hw)⟩
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨w, hcl⟩
    exact ⟨y, hy.2, hy.1⟩
  obtain ⟨w1, hw1⟩ := ((countable_range z).mono inter_subset_left :
    S.Countable).exists_eq_range hSne
  have hw1d : denseList A w1 := by
    refine ⟨fun y hy => ?_, fun w hw => ?_⟩
    · rw [← hw1] at hy
      exact hy.2
    · have hcl : w ∈ closure (points A ∩ range z) :=
        hAo.inter_closure ⟨hw, hz.2 (hAUs hw)⟩
      rwa [inter_comm, ← hSdef, hw1] at hcl
  have hw1z : ∀ n, ∃ i, z i = w1 n := fun n => by
    have : w1 n ∈ S := by rw [hw1]; exact mem_range_self n
    exact this.1
  have hw1A : ∀ n, w1 n ∈ points A := fun n => by
    have : w1 n ∈ S := by rw [hw1]; exact mem_range_self n
    exact this.2
  -- the draw
  set β : ℝ := θ + j * p.r / p.σ with hβ
  set zr : List2 := ![wD, w1] with hzrdef
  have hzr : ∀ i, denseList A (zr i) := by
    intro i
    fin_cases i
    · exact hwD
    · exact hw1d
  set θr : Fin 2 → ℝ := fun _ => β with hθr
  obtain ⟨μ, Q, he⟩ := drawRows hkf A hA zr hzr θr
  haveI : IsMarkovKernel Q := he.2.1
  have hfam := he.1.2
  haveI : IsProbabilityMeasure μ := hfam.2.1
  obtain ⟨A₀, B₀, hA₀, hB₀, h₀⟩ := hitRun hkf (N27_5.banks hkf) P hP hD hA hDA hAW d hd j he 0
  -- the short helpers, for each ray of the first row
  let ra : ℕ × ℕ → Draw → ℕ → Passage := fun c y i => Passage.ray A
    (zr (if i = 0 then 0 else 1) (if i = 0 then c.1 else i - 1))
    (y (if i = 0 then 0 else 1, if i = 0 then c.1 else i - 1, if i = 0 then c.2 else 0))
    p.q β
  have hshort : ∀ c : ℕ × ℕ, ∀ᵐ q ∂μ,
      ∀ r u v, r < u → u < v → (ra c q.2 0).freshInterval r v →
        ∀ O ∈ 𝓝 ((ra c q.2 0).pos r),
          ∃ i : ℕ, i ≠ 0 ∧ (ra c q.2 0).confinedHelper (ra c q.2 i) p.q r u v O := by
    intro c
    set ix : ℕ → Lab := fun i =>
      (if i = 0 then 0 else 1, if i = 0 then c.1 else i - 1, if i = 0 then c.2 else 0) with hix
    have hixi : Function.Injective ix := by
      intro i i' h
      simp only [hix, Prod.mk.injEq] at h
      rcases Nat.eq_zero_or_pos i with hi | hi <;> rcases Nat.eq_zero_or_pos i' with hi' | hi'
      · rw [hi, hi']
      · rw [if_pos hi, if_neg hi'.ne'] at h
        exact absurd h.1 (by decide)
      · rw [if_neg hi.ne', if_pos hi'] at h
        exact absurd h.1 (by decide)
      · rw [if_neg hi.ne', if_neg hi'.ne', if_neg hi.ne', if_neg hi'.ne'] at h
        omega
    have hf : OrdinaryFamily (Background.proper A (fun _ => 0)) p.q μ
        (fun i => zr (ix i).1 (ix i).2.1) (fun _ => β) Prod.fst (fun q i => q.2 (ix i)) :=
      ⟨hkf, hfam.1, hfam.2.1, hfam.2.2.1, fun i => hfam.2.2.2.1 (ix i),
        N29_2.independentOver_precomp_map hfam.2.2.2.2 ix hixi (fun _ y => y)
          (fun _ => measurable_id)⟩
    have hdense : denseList (Background.proper A (fun _ => 0)).U
        (fun i : ℕ => zr (ix (i + 1)).1 (ix (i + 1)).2.1) := by
      have : (fun i : ℕ => zr (ix (i + 1)).1 (ix (i + 1)).2.1) = w1 := by
        funext i
        simp only [hix, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
          Nat.add_sub_cancel]
        rfl
      rw [this]
      exact hw1d
    exact hs (Background.proper A (fun _ => 0)) μ (fun i => zr (ix i).1 (ix i).2.1) β Prod.fst
      (fun q i => q.2 (ix i)) hf hdense
  -- the test of the prescribed helpers
  have htop : (Background.proper A (fun _ => 0)).U ≠ ⊤ := by
    intro e
    obtain ⟨c, ρ, -, hc⟩ := hA
    change A = ⊤ at e
    have hu : points A = univ := by rw [e]; rfl
    have hb : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← hu, hc]; exact isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have htest : ∀ i : ℕ, ∀ᵐ q ∂μ,
      (q.2 (1, i, 0), moveField (around A (w1 i)) (w1 i) (β * chi p.q) q.1)
        ∈ B A (w1 i) β := by
    intro i
    have h1 := (hfam.2.2.2.1 (1, i, 0)).2.2
    dsimp only at h1
    rw [if_neg htop] at h1
    obtain ⟨haem, hmap⟩ := h1
    have h2 := hB A (w1 i) β (hw1A i) hGA (hconn hA)
    have hm : (fun _ : ℂ => (0 : ℝ) + β * (Seed.flow p.q 0 0).σ) = fun _ => β * chi p.q := by
      funext _
      rw [zero_add]
      rfl
    have hmap' : μ.map (fun q => (q.2 (1, i, 0),
        moveField (around A (w1 i)) (w1 i) (β * chi p.q) q.1))
        = maximal (.flow p.q 0 0) (around A (w1 i)) (fun _ => β * chi p.q) := by
      rw [← hm]
      exact hmap
    rw [← hmap'] at h2
    exact ae_of_ae_map haem h2
  have hpg : (Seed.flow p.q 0 0).good := by
    refine ⟨hkf.1, ?_⟩
    simp [Seed.flow]
    linarith [hkf.2]
  have hlive1 : ∀ i : ℕ, ∀ᵐ q ∂μ,
      N27_1.liveSample (Passage.ray A (w1 i) (q.2 (1, i, 0)) p.q β) (w1 i) := by
    intro i
    obtain ⟨hE1, h1⟩ := ae_rayReg (b := Background.proper A (fun _ => 0))
      (p := Seed.flow p.q 0 0) hpg (by simpa [Seed.flow] using hk) hfam.1
      (hfam.2.2.2.1 (1, i, 0))
    filter_upwards [h1] with q hq
    exact (N27_1.ArcSample (N27_1.ClockLog (N27_1.StageOrder hE1 hq.cons hq.cont) hE1
      hq.stage) p.q β).1
  have hG : ∀ᵐ f ∂diskLaw0 A,
      (∀ a : Passage, ContinuousOn a.pos a.I → -a.offset = θr 0 * chi p.q →
        ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField D f) a s (zr 0) → Appears D A (zr 0) y 0 a s) ∧
      ∀ᵐ y ∂Q f, (f, y) ∈ B₀ ∧
        (∀ c : ℕ × ℕ, ∀ r u v, r < u → u < v → (ra c y 0).freshInterval r v →
          ∀ O ∈ 𝓝 ((ra c y 0).pos r),
            ∃ i : ℕ, i ≠ 0 ∧ (ra c y 0).confinedHelper (ra c y i) p.q r u v O) ∧
        (∀ i : ℕ, (y (1, i, 0), moveField (around A (w1 i)) (w1 i) (β * chi p.q) f)
          ∈ B A (w1 i) β) ∧
        ∀ i : ℕ, N27_1.liveSample (Passage.ray A (w1 i) (y (1, i, 0)) p.q β) (w1 i) := by
    have h1 := (ae_all_iff.2 hshort).and ((ae_all_iff.2 htest).and (ae_all_iff.2 hlive1))
    rw [he.2.2.1] at h1
    have h2 := Measure.ae_ae_of_ae_compProd h1
    filter_upwards [hB₀, h2, realizeLists hkf hr hD hA hDA he 0] with f h3 h4 h5
    refine ⟨h5, ?_⟩
    filter_upwards [h3, h4] with y h6 h7
    exact ⟨h6, h7.1, h7.2.1, h7.2.2⟩
  have hext := extend_read (μ := diskLaw0 A) (P := P)
    (L := fun f : Fld A => restrictField E f) (IGBlueprint.Lib.N2_3R.measurable_restrictField hElA)
    hRm hac hG
  obtain ⟨hEx, hReg⟩ := ae_rayReg (b := b) (p := p) (P := P) (z := 0) (θ := θ)
    (h := Prod.fst) (γ := Prod.snd) hp hk hfits hS
  filter_upwards [hext, hA₀, hlist, hReg, ae_rayNoCross hp hk hfits hS]
    with x hx hx₀ hxl hreg hncr
  intro s hlive hvis hmark hsD
  obtain ⟨f, hfE, hGf⟩ := hx.exists
  have hfE' : restrictField E f = restrictField E (l.field W p x.1) := hfE
  have hfD : restrictField D f = restrictField D (d.read W x) := by
    have := congrArg (restrictField D) hfE'
    rwa [N21_2.restrictField_trans hDlE hElA, N21_2.restrictField_trans hDlE hElW] at this
  set a : Passage := Passage.fromRay b.U 0 x.2 p θ j with hadef
  have hfacts := line_facts (U := b.U) (z := 0) (γ := x.2) hEx hreg p θ j
  change (∀ t ∈ a.I, Iic t ⊆ a.I) ∧ ContinuousOn a.pos a.I ∧
    ∀ t ∈ a.I, a.localArc t ∧ a.pos t = Ray.atPoint b.U 0 x.2 t at hfacts
  obtain ⟨hdown, hacont, hat⟩ := hfacts
  have hoff : -a.offset = θr 0 * chi p.q := by
    change -(-θ * p.σ - (j : ℝ) * p.r) = (θ + j * p.r / p.σ) * chi p.q
    have : p.σ = chi p.q := rfl
    rw [this]
    field_simp
    ring
  have hya := hGf.1 a hacont hoff
  obtain ⟨y, ⟨hyB, hyS, hyT, hyL⟩, hyapp⟩ := (hGf.2.and hya).exists
  have hsI : s ∈ a.I := hlive
  have hsD' : a.pos s ∈ points D := by rw [(hat s hsI).2]; exact hsD
  have hon : OnList R (restrictField D f) a s (zr 0) := by
    have h1 := hxl s (by
      rw [hline]
      show N27_5.Visible R (restrictField D (l.field W p x.1)) a s
      exact hvis)
    rw [hline] at h1
    rw [hfD]
    exact h1
  obtain ⟨lq, rq, hlq, hrq, hIq, hinjq, jj, n, e, hruns⟩ := hyapp s hon
  -- a fresh time of the visit in the small disk
  have hnhds : a.pos ⁻¹' points D ∈ 𝓝 s := by
    have hopen : a.I ∈ 𝓝 s := by
      have hreglog := N27_1.ClockLog
        (N27_1.StageOrder hEx hreg.cons hreg.cont) hEx hreg.stage
      exact hreglog.1.mem_nhds hsI
    exact (hacont.continuousAt hopen).preimage_mem_nhds (D.isOpen.mem_nhds hsD')
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set α : ℝ := max (lq : ℝ) (s - δ / 2) with hαdef
  have hαs : α < s := max_lt hlq (by linarith)
  have hαI : Icc α s ⊆ Icc (lq : ℝ) rq :=
    Icc_subset_Icc (le_max_left _ _) hrq.le
  obtain ⟨s0, hs0, hfr0⟩ := fresh_between (U := b.U) (z := 0) (γ := x.2) hEx hreg hncr p θ j
    hαs hsI (hinjq.mono hαI)
  change s0 ∈ Ioo α s at hs0
  change a.fresh s0 at hfr0
  have hJD : ∀ t ∈ Icc s0 s, a.pos t ∈ points D := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : s - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) (hs0.1.trans_le ht.1)
    exact ⟨by linarith, by linarith [ht.2]⟩
  have hJI : Icc s0 s ⊆ a.I := fun t ht => hdown s hsI ht.2
  have hmark0 : l.marked b.U x.2 s0 j := by
    have hreglog := N27_1.ClockLog
      (N27_1.StageOrder hEx hreg.cons hreg.cont) hEx hreg.stage
    have hlD : l.«over» W := hlo
    have hposexp : ∀ t ∈ a.I,
        a.pos t = Complex.exp (deck j (Ray.logPath (around b.U 0) x.2 t)) := by
      intro t _
      show Complex.exp (deck j (Ray.logPath (around b.U 0) x.2 t)) + 0 = _
      rw [add_zero]
    have hposW : ∀ t ∈ Icc s0 s, a.pos t ∈ points W := fun t ht => hDlW (hJD t ht)
    have hf : ContinuousOn (fun t => l.log (a.pos t)) (Icc s0 s) :=
      hlD.1.continuousOn.comp (hacont.mono hJI) hposW
    have hg : ContinuousOn (fun t => deck j (Ray.logPath (around b.U 0) x.2 t)) (Icc s0 s) := by
      have h1 : ContinuousOn (Ray.logPath (around b.U 0) x.2) (Icc s0 s) :=
        hreglog.2.2.2.1.mono hJI
      exact h1.add continuousOn_const
    have hexp : ∀ t ∈ Icc s0 s, Complex.exp (l.log (a.pos t)) =
        Complex.exp (deck j (Ray.logPath (around b.U 0) x.2 t)) := by
      intro t ht
      rw [hlD.2 _ (hposW t ht), hlz, sub_zero]
      exact hposexp t (hJI ht)
    have hats : ∀ t ∈ a.I, Ray.atPoint b.U l.z x.2 t = a.pos t := by
      intro t ht
      rw [hlz]
      exact (hat t ht).2.symm
    have hends : l.log (a.pos s) = deck j (Ray.logPath (around b.U 0) x.2 s) := by
      have h1 := hmark
      unfold Sheet.marked at h1
      rwa [hats s hsI, hlz] at h1
    have h := lift_eqOn isPreconnected_Icc hf hg hexp (right_mem_Icc.2 hs0.2.le) hends
      (left_mem_Icc.2 hs0.2.le)
    unfold Sheet.marked
    rw [hats s0 (hJI (left_mem_Icc.2 hs0.2.le)), hlz]
    exact h
  have hs0q : s0 ∈ Ioo (lq : ℝ) rq :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hs0.1, hs0.2.trans hrq⟩
  have hsame := (h₀ x hx₀).2.2 f y hyB hfD
  rw [hline] at hsame
  obtain ⟨l', r', φ, hlv, hl'r', hI', hinj', hfresh, hφ, hsr⟩ :=
    hsame lq rq jj n e (hlq.trans hrq) hIq hinjq hruns s0 hs0q hfr0
      (hJD s0 (left_mem_Icc.2 hs0.2.le)) hmark0
  set u : Passage := auxRay p.q A zr θr y (0, jj, n) with hudef
  have hlqrq : (lq : ℝ) < rq := hlq.trans hrq
  have hgood : Good a u p.q lq rq φ s0 := good_of_sameRead hφ hs0q.1 hs0q.2 hinj' hsr
  -- the matched time of the visit
  have hsq : s ∈ Icc (lq : ℝ) rq := ⟨hlq.le, hrq.le⟩
  have hφs : φ s ∈ Ioo l' r' :=
    ⟨hφ.left ▸ hφ.mono (left_mem_Icc.2 hlqrq.le) hsq hlq,
      hφ.right ▸ hφ.mono hsq (right_mem_Icc.2 hlqrq.le) hrq⟩
  have hucont : ContinuousOn u.pos u.I := hlv.2.2.2.1
  have huopen : IsOpen u.I := hlv.1
  have hφsI : φ s ∈ u.I := hI' (Ioo_subset_Icc_self hφs)
  have hupos : u.pos (φ s) = a.pos s := (hφ.pos s hsq).symm
  have hunhds : u.pos ⁻¹' points D ∩ Ioo l' r' ∈ 𝓝 (φ s) := by
    refine inter_mem ?_ (Ioo_mem_nhds hφs.1 hφs.2)
    refine (hucont.continuousAt (huopen.mem_nhds hφsI)).preimage_mem_nhds
      (D.isOpen.mem_nhds ?_)
    rw [hupos]
    exact hsD'
  obtain ⟨η, hη, hηball⟩ := Metric.mem_nhds_iff.1 hunhds
  set r0 : ℝ := φ s - η / 2 with hr0
  set u0 : ℝ := φ s - η / 4 with hu0
  set v0 : ℝ := φ s + η / 2 with hv0
  have hr0u0 : r0 < u0 := by rw [hr0, hu0]; linarith
  have hu0v0 : u0 < v0 := by rw [hu0, hv0]; linarith
  have hu0s : u0 < φ s := by rw [hu0]; linarith
  have hsv0 : φ s < v0 := by rw [hv0]; linarith
  have hK : ∀ w ∈ Icc r0 v0, u.pos w ∈ points D ∧ w ∈ Ioo l' r' := by
    intro w hw
    have : w ∈ Metric.ball (φ s) η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 := hw.1
      have h2 := hw.2
      rw [hr0] at h1
      rw [hv0] at h2
      exact ⟨by linarith, by linarith⟩
    exact hηball this
  have hr0v0 : r0 < v0 := hr0u0.trans hu0v0
  have hufr : u.freshInterval r0 v0 :=
    ⟨hr0v0, fun w hw => hI' (Ioo_subset_Icc_self (hK w hw).2), fun w hw => hfresh w (hK w hw).2⟩
  have hOE : points E ∈ 𝓝 (u.pos r0) :=
    E.isOpen.mem_nhds (hDlE (hK r0 (left_mem_Icc.2 hr0v0.le)).1)
  -- the prescribed helper
  obtain ⟨i, hi0, s1, hs1, t, htI, w, hwI, htw, hearly, hagree, hbfr, -⟩ :=
    hyS (jj, n) r0 u0 v0 hr0u0 hu0v0 hufr (points E) hOE
  set c : Passage := Passage.ray A (w1 (i - 1)) (y (1, i - 1, 0)) p.q β with hcdef
  have hci : ra (jj, n) y i = c := by
    simp only [ra]
    rw [if_neg hi0, if_neg hi0, if_neg hi0]
    rfl
  have hu' : ra (jj, n) y 0 = u := rfl
  rw [hci] at htI hwI hearly hagree hbfr
  rw [hu'] at hagree
  have hs1v0 : s1 < v0 := hs1.2.trans hu0v0
  have hs1s : s1 < φ s := hs1.2.trans hu0s
  have hsubK : Icc s1 v0 ⊆ Icc r0 v0 := Icc_subset_Icc_left hs1.1.le
  have hmovu : Moving u s1 v0 := fun q hq => by
    have hq' := (hK q (hsubK hq)).2
    exact (hlv.2.2.2.2.2 q (hI' (Ioo_subset_Icc_self hq'))).2
  have hmovc : Moving c t w := fun q hq => (hbfr.2.2 q hq).1
  have hcI : Icc t w ⊆ c.I := hbfr.2.1
  -- the line of the prescribed helper
  have hcl : N27_1.liveSample c (w1 (i - 1)) := hyL (i - 1)
  have hcdown : ∀ q ∈ c.I, Iic q ⊆ c.I := hcl.2.2.1
  have hccont : ContinuousOn c.pos c.I := hcl.2.2.2.1
  have hucont' : ContinuousOn u.pos (Icc s1 v0) :=
    hucont.mono fun q hq => hI' (Ioo_subset_Icc_self (hK q (hsubK hq)).2)
  have huinj' : InjOn u.pos (Icc s1 v0) :=
    hinj'.mono fun q hq => Ioo_subset_Icc_self (hK q (hsubK hq)).2
  obtain ⟨ψ, hψ, hgψ⟩ := corr_of_agreesOn hs1v0 htw hucont' huinj' (hccont.mono hcI) hmovc hagree
  -- pull the two ends back to the line
  obtain ⟨α', hα', hφα⟩ := hφ.onto (show s1 ∈ Icc l' r' from
    Ioo_subset_Icc_self (hK s1 (hsubK (left_mem_Icc.2 hs1v0.le))).2)
  obtain ⟨β', hβ', hφβ⟩ := hφ.onto (show v0 ∈ Icc l' r' from
    Ioo_subset_Icc_self (hK v0 (right_mem_Icc.2 hr0v0.le)).2)
  have hα's : α' < s := by
    refine (hφ.mono.lt_iff_lt hα' hsq).1 ?_
    rw [hφα]; exact hs1s
  have hsβ' : s < β' := by
    refine (hφ.mono.lt_iff_lt hsq hβ').1 ?_
    rw [hφβ]; exact hsv0
  have hαβ' : α' < β' := hα's.trans hsβ'
  have hsubα : Icc α' β' ⊆ Icc (lq : ℝ) rq := Icc_subset_Icc hα'.1 hβ'.2
  have hmapα : ∀ q ∈ Icc α' β', φ q ∈ Icc s1 v0 := by
    intro q hq
    constructor
    · rw [← hφα]
      exact hφ.mono.monotoneOn hα' (hsubα hq) hq.1
    · rw [← hφβ]
      exact hφ.mono.monotoneOn (hsubα hq) hβ' hq.2
  have hcomp : Corr a c α' β' t w (ψ ∘ φ) := by
    refine ⟨fun q hq q' hq' h => hψ.mono (hmapα q hq) (hmapα q' hq') (hφ.mono (hsubα hq)
      (hsubα hq') h), hψ.cont.comp (hφ.cont.mono hsubα) hmapα, ?_, ?_, ?_, ?_⟩
    · show ψ (φ α') = t
      rw [hφα]; exact hψ.left
    · show ψ (φ β') = w
      rw [hφβ]; exact hψ.right
    · intro q hq
      obtain ⟨m, hm, rfl⟩ := hψ.onto hq
      obtain ⟨m', hm', hmm⟩ := hφ.onto (show m ∈ Icc l' r' from
        Ioo_subset_Icc_self (hK m (hsubK hm)).2)
      refine ⟨m', ⟨?_, ?_⟩, by show ψ (φ m') = ψ m; rw [hmm]⟩
      · refine (hφ.mono.le_iff_le hα' hm').1 ?_
        rw [hφα, hmm]; exact hm.1
      · refine (hφ.mono.le_iff_le hm' hβ').1 ?_
        rw [hmm, hφβ]; exact hm.2
    · intro q hq
      show a.pos q = c.pos (ψ (φ q))
      rw [hφ.pos q (hsubα hq), hψ.pos _ (hmapα q hq)]
  have haI : Icc α' β' ⊆ a.I := hsubα.trans hIq
  have hmova : Moving a α' β' := fun q hq => (hat q (haI hq)).1
  -- the argument identity, carried through both matchings
  have hmovu' : Moving u l' r' := fun q hq => (hlv.2.2.2.2.2 q (hI' hq)).2
  have hmovaq : Moving a lq rq := fun q hq => (hat q (hIq hq)).1
  have hgoodα : Good a u p.q lq rq φ α' :=
    good_const hlqrq hφ hmovaq hmovu' (Ioo_subset_Icc_self hs0q) hα' hgood
  have hgoodc : Good a c p.q α' β' (ψ ∘ φ) α' := by
    have hcα : ContinuousWithinAt φ (Icc α' β') α' :=
      (hφ.cont.mono hsubα) α' (left_mem_Icc.2 hαβ'.le)
    have hT : Tendsto (fun r : ℝ × ℝ => (φ r.1, φ r.2))
        (𝓝[Icc α' β' ×ˢ Icc α' β'] (α', α')) (𝓝 (s1, s1)) := by
      have h1 : ContinuousWithinAt (fun r : ℝ × ℝ => (φ r.1, φ r.2))
          (Icc α' β' ×ˢ Icc α' β') (α', α') :=
        (hcα.comp (x := (α', α')) continuousWithinAt_fst mapsTo_fst_prod).prodMk
          (hcα.comp (x := (α', α')) continuousWithinAt_snd mapsTo_snd_prod)
      have h2 := h1.tendsto
      simp only [hφα] at h2
      exact h2
    have e2 := hT.eventually hgψ
    have e3 := hgoodα.filter_mono
      (nhdsWithin_le_nhds (s := Icc α' β' ×ˢ Icc α' β') (a := (α', α')))
    have e4 : ∀ᶠ r in 𝓝[Icc α' β' ×ˢ Icc α' β'] (α', α'), r.1 < r.2 →
        a.offset + chi p.q * a.arg r.1 r.2
          = c.offset + chi p.q * c.arg ((ψ ∘ φ) r.1) ((ψ ∘ φ) r.2) := by
      filter_upwards [e2, e3, self_mem_nhdsWithin] with r h2 h3 hrm hlt
      exact (h3 (hsubα hrm.1) (hsubα hrm.2) hlt).trans
        (h2 (hmapα _ hrm.1) (hmapα _ hrm.2) (hφ.mono (hsubα hrm.1) (hsubα hrm.2) hlt))
    exact (eventually_nhdsWithin_iff.1 e4).mono fun r h h1 h2 h3 => h ⟨h1, h2⟩ h3
  have hagree' : a.agreesOn c p.q α' β' t w :=
    agreesOn_of_corr hαβ' htw hcomp (hacont.mono haI) (hinjq.mono hsubα) (hccont.mono hcI)
      hmova hmovc (left_mem_Icc.2 hαβ'.le) hgoodc
  -- the whole past of the helper stays in the middle disk
  have hcomp2 : IsCompact (u.pos '' Icc s1 v0) := isCompact_Icc.image_of_continuousOn hucont'
  have huE : u.pos '' Icc s1 v0 ⊆ points E := by
    rintro _ ⟨q, hq, rfl⟩
    exact hDlE (hK q (hsubK hq)).1
  have hcpiece : c.pos '' Icc t w ⊆ u.pos '' Icc s1 v0 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨m, hm, rfl⟩ := hψ.onto hq
    exact ⟨m, hm, hψ.pos m hm⟩
  have hearlyw : c.earlier w ⊆ points E := by
    have h1 : c.pos '' (c.I ∩ Iic w) ⊆ c.earlier t ∪ u.pos '' Icc s1 v0 := by
      rintro _ ⟨q, ⟨hqI, hqw⟩, rfl⟩
      rcases le_total q t with h | h
      · exact Or.inl (subset_closure ⟨q, ⟨hqI, h⟩, rfl⟩)
      · exact Or.inr (hcpiece ⟨q, ⟨h, hqw⟩, rfl⟩)
    have h2 := closure_minimal h1 (IsClosed.union
      (show IsClosed (c.earlier t) from isClosed_closure) hcomp2.isClosed)
    exact h2.trans (union_subset hearly huE)
  have hseed : w1 (i - 1) ∈ points E := by
    refine hearly ?_
    refine mem_closure_of_tendsto hcl.2.2.2.2.1 ?_
    filter_upwards [eventually_le_atBot t] with q hq
    exact ⟨q, ⟨hcdown t htI hq, hq⟩, rfl⟩
  obtain ⟨iz, hiz⟩ := hw1z (i - 1)
  have haround : ∀ v, v ∈ points (around A (w1 (i - 1))) ↔ v + w1 (i - 1) ∈ points A := by
    intro v
    change A = ⊤ → False at htop
    unfold around
    rw [if_neg htop]
    show v ∈ interior {v | v + w1 (i - 1) ∈ points A} ↔ _
    have ho : IsOpen {v : ℂ | v + w1 (i - 1) ∈ points A} :=
      A.isOpen.preimage (continuous_id.add continuous_const)
    rw [ho.interior_eq]
    rfl
  have hfield : moveField E (-(w1 (i - 1))) (-β * chi p.q)
      (moveField (around A (w1 (i - 1))) (w1 (i - 1)) (β * chi p.q) f) = l.field E p x.1 := by
    have h1 := move_there_back (W := A) (D := around A (w1 (i - 1))) (A := E)
      (z := -(w1 (i - 1))) (c := β * chi p.q) f
      (fun v hv => (haround _).2 (by rw [neg_add_cancel_right]; exact hElA hv))
      (fun v hv => by rw [sub_neg_eq_add]; exact (haround v).1 hv)
    rw [neg_neg] at h1
    rw [neg_mul, h1, hfE']
    exact read_restrict l p hlo (hsub hWU) hElW x.1
  refine ⟨A, E, l, iz, hGA, hconn hA, hAU, hEA, hconn hE, hlz, over_mono hlo hAlW, hmark, ?_⟩
  rw [hiz]
  refine ⟨hseed, (y (1, i - 1, 0),
    moveField (around A (w1 (i - 1))) (w1 (i - 1)) (β * chi p.q) f), hyT (i - 1),
    hfield, α', β', t, w, hα's, hsβ', haI, hbfr, hearlyw, hagree'⟩

end IGBlueprint.Lib.N28_2
