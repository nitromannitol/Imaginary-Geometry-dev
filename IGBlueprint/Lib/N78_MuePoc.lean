import IGBlueprint.Lib.N78_MueLow
import IGBlueprint.Lib.N78_MueCut
import IGBlueprint.Lib.N78_MuaPtx
import IGBlueprint.Lib.N78_MxsLow

/-!
# Node 78.1, `pair_agree_boundary`: `PocketFitStep` is proved

A pocket has the bank on one ray of its chart and the held line `G` (`A`, or `A` moved down by one turn) on the other. `path_runs`: the path ray runs forward along `G`.
`pocketFitStep`: the turn which is `-π/2` on the bank gives the secants of `G` (`view_bank`, `look_side`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulHld (Arm Reads pt_emb)
open IGBlueprint.Lib.N79_1RulWal (exists_runs later ray_up ray_down ray_abs diag_lift pairLift_turn)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail Fits chart_strip chart_inj chart_cont chart_zero chart_image)
open IGBlueprint.Lib.N78_Mua (Reg real_cl real_bot base_reg hold_of cleanBank pocket_strip side_heights pocket_iff lift)

variable {I : AnnularCut} {A : Curve} {D : Chamber} {r : Bool}

/-- A curve in the closed strip is the part of its line there. -/
theorem arm_reads {B : Curve} {e M Y : ℝ} (P : Arm B e M Y) {G : ℝ → ℂ} (hG : range G = range (ext B)) : N79_1RulHld.Reads B G M := by
  refine ⟨P.pole, fun z => ?_⟩
  rw [hG, P.range_iff]
  constructor
  · intro h
    refine ⟨Or.inr (Or.inl h), ?_⟩
    obtain ⟨t, ht, e1⟩ := h
    have := P.re t ht
    rw [e1] at this; exact this
  · rintro ⟨h | h | h, h1⟩
    · have h2 : B.start = pt z := by
        rw [P.start]; refine congrArg pt (Complex.ext ?_ ?_)
        · simpa using le_antisymm h1.1 h.1
        · simpa using h.2.symm
      rw [← h2]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact h
    · have h2 : B.finish = pt z := by
        rw [P.finish]; refine congrArg pt (Complex.ext ?_ ?_)
        · simpa using le_antisymm h.1 h1.2
        · simpa using h.2.symm
      rw [← h2]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The shifted line of a crossing. -/
theorem lane_arm {e M Y : ℝ} (P : Arm A e M Y) (n : ℤ) : ∃ C, Lane2 (deck n ∘ ext A) M (Y + fullTurn * n) C 1 (e + fullTurn * n) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image (f := fun t => |(ext A t).im|)
    (continuous_abs.comp (Complex.continuous_im.comp P.proper.cont)).continuousOn
  have dre : ∀ t, ((deck n ∘ ext A) t).re = (ext A t).re := fun t => by simp [deck]
  have dim : ∀ t, ((deck n ∘ ext A) t).im = (ext A t).im + fullTurn * n := fun t => by simp [deck]
  refine ⟨|C| + |e| + |Y| + |fullTurn * n|, N29_2.properLine_deck P.proper n, fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t ht => ?_⟩
  · refine Complex.ext ?_ ?_
    · rw [dre, P.ext_right ht]; simp
    · rw [dim, P.ext_right ht]; simp
  · rw [dre] at ht
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with h | h
    · rw [P.ext_right h.ge, h] at ht; simp at ht
    · exact absurd (P.re_lt h) (not_lt.2 ht.le)
  · rw [dim]
    refine (abs_add_le _ _).trans ?_
    have : |(ext A t).im| ≤ |C| + |e| + |Y| := by
      have a1 := abs_nonneg C
      have a2 := abs_nonneg e
      have a3 := abs_nonneg Y
      rcases le_total t 0 with h | h
      · rw [P.ext_left h]; simp; linarith
      · rcases le_total t 1 with h1 | h1
        · linarith [hC ⟨t, ⟨h, h1⟩, rfl⟩, le_abs_self C]
        · rw [P.ext_right h1]; simp; linarith
    linarith
  · rw [dre] at ht
    have h : t ≤ 0 := by
      by_contra h
      exact absurd (P.re_nonneg (not_le.1 h).le) (not_le.2 ht)
    rw [dim, P.ext_left h]; simp

/-- The chart of a pocket in the plane. -/
theorem pocket_plane (pl : pole ∉ (lift A r).trace) (hP : E3.Pocket I A r D) : (∀ z ∈ closure H, D.chart (pt z) = pt (localCoord D.chart z)) ∧
    ContinuousOn (localCoord D.chart) (closure H) ∧ InjOn (localCoord D.chart) (closure H) ∧ DifferentiableOn ℂ (localCoord D.chart) H ∧
      ∀ z ∈ H, localCoord D.chart z ∈ I.gap A false ∧ (localCoord D.chart z).re ∈ Ioo 0 I.modulus := by
  have hs := pocket_strip hP
  obtain ⟨-, hm, hg, -, he, -, -, hw⟩ := pocket_iff.1 hP
  have hc := (chart_strip hm).1.1.1
  have hU : ∀ z ∈ H, D.chart (pt z) ∈ D.U := fun z hz => hc.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have pb : pole ∉ I.base := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  have nep : ∀ z ∈ closure H, D.chart (pt z) ≠ pole := fun z hz => by
    have hz0 : 0 ≤ z.im := N79_1RulWal.mem_cl.1 hz
    rcases hz0.eq_or_lt with h | h
    · have ez : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h.symm)
      rw [ez]
      rcases eq_or_ne z.re 0 with h0 | h0
      · rw [h0, Complex.ofReal_zero, chart_zero hm]; exact fun h' => pl (h' ▸ he.1)
      · have h1 : 0 < |z.re| := abs_pos.2 h0
        obtain ⟨w1, w2⟩ := hw |z.re| h1
        have key : ∀ x : ℝ, (x = |z.re| ∨ x = -|z.re|) → D.chart (realPt x) ≠ pole := by
          rintro x (rfl | rfl) h'
          · cases r
            · simp only [Bool.false_eq_true, ite_false] at w2; exact pl (h' ▸ w2)
            · simp only [ite_true] at w1; exact pb (h' ▸ w1.1)
          · cases r
            · simp only [Bool.false_eq_true, ite_false] at w1; exact pb (h' ▸ w1.1)
            · simp only [ite_true] at w2; exact pl (h' ▸ w2)
        exact key z.re (by rcases abs_choice z.re with h | h <;> [left; right] <;> linarith)
    · intro h'
      obtain ⟨u, -, h2⟩ := hs (hU z h)
      rw [h'] at h2; exact OnePoint.coe_ne_infty u h2
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half (N79_1RulWal.mem_cl.1 hz)
  have hv : ∀ z ∈ closure H, D.chart (pt z) = pt (localCoord D.chart z) := fun z hz => by
    obtain ⟨u, hu⟩ := N79_1RulHld.exists_pt (nep z hz)
    show _ = pt (value (D.chart (pt z))); rw [hu]; rfl
  refine ⟨hv, pt_emb.isInducing.continuousOn_iff.2 (((chart_cont hm).comp pt_emb.continuous.continuousOn hcl).congr fun z hz => (hv z hz).symm),
    fun z hz w hw h => pt_emb.injective (chart_inj hm (hcl z hz) (hcl w hw) (by rw [hv z hz, hv w hw, h])), (N78_Mua.disk_map hm hs).1, fun z hz => ?_⟩
  · have h1 := hU z hz
    rw [hv z (subset_closure hz)] at h1
    obtain ⟨u, hu, e1⟩ := hs h1
    obtain ⟨w, hw', e2⟩ := hg h1
    exact ⟨by rw [← pt_emb.injective e2]; exact hw', by rw [← pt_emb.injective e1]; exact hu⟩

/-- **The path ray of a pocket runs forward along the line.** -/
theorem path_runs {B : Curve} {M : ℝ} {G : ℝ → ℂ} (hG : ProperLine G) (hR : N79_1RulHld.Reads B G M) (hs : B.start = pt (G 0)) (hneg : ∀ t < 0, (G t).re < 0)
    (hm : D.marked) (hv : ∀ z ∈ closure H, D.chart (pt z) = pt (localCoord D.chart z)) (fc : ContinuousOn (localCoord D.chart) (closure H))
    (fi : InjOn (localCoord D.chart) (closure H)) (e : Side) (he : D.enter ∈ B.trace) (hl : D.leave ∈ B.trace)
    (hlt : B.firstTime {D.enter} < B.firstTime {D.leave}) (hpath : ∀ ξ : ℝ, 0 < ξ → D.chart (realPt (e.sign * ξ)) ∈ B.trace) :
    ∃ a a' ρ, N79_1RulWal.Runs (fun x : ℝ => localCoord D.chart ((e.sign * x : ℝ) : ℂ)) G a a' ρ := by
  set f := localCoord D.chart with hf
  have he0 : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have h00 : (0 : ℂ) ∈ closure H := by simpa using real_cl 0
  have ent : D.enter = pt (f 0) := (chart_zero hm).symm.trans (hv 0 h00)
  obtain ⟨q, hq⟩ := N79_1RulHld.exists_pt (fun h => hR.pole (h ▸ hl) : D.leave ≠ pole)
  obtain ⟨⟨a, ha⟩, -⟩ := (hR.mem _).1 (ent ▸ he)
  obtain ⟨⟨a', ha'⟩, -⟩ := (hR.mem _).1 (hq ▸ hl)
  have haa : a < a' := later hG hR hs hneg (by rw [ha, ← ent]; exact he) (by rw [ha', ← hq]; exact hl) (by rw [ha, ha', ← ent, ← hq]; exact hlt)
  have hc1 : Continuous fun x : ℝ => ((e.sign * x : ℝ) : ℂ) := by fun_prop
  have lim : Tendsto (fun x : ℝ => f ((e.sign * x : ℝ) : ℂ)) atTop (𝓝 q) := by
    rw [pt_emb.isInducing.tendsto_nhds_iff, ← hq, ← (chart_strip hm).1.2.2]
    have h1 : Tendsto (fun x : ℝ => pt ((e.sign * x : ℝ) : ℂ)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun x => N9_8.realPt_mem_closure_half _⟩
      refine Tendsto.comp (g := pt) (y := cocompact ℂ) (by rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty) ?_
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun x => ?_) tendsto_id
      have : |e.sign| = 1 := by cases e <;> simp [Side.sign]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, this, one_mul]
      exact le_abs_self x
    refine ((chart_cont hm pole N1_1.pole_mem_closure_half).tendsto.comp h1).congr fun x => ?_
    exact hv _ (real_cl _)
  obtain ⟨ρ, hρ⟩ := exists_runs (u := fun x : ℝ => f ((e.sign * x : ℝ) : ℂ)) hG (fc.comp hc1.continuousOn fun x _ => real_cl _)
    (fun x _ y _ h => by
      have h1 := fi (real_cl _) (real_cl _) h
      have h2 : e.sign * x = e.sign * y := by exact_mod_cast h1
      exact mul_left_cancel₀ he0 h2)
    (fun x hx => by
      rcases hx.eq_or_lt with h | h
      · rw [← h]; simp only [mul_zero, Complex.ofReal_zero]; exact ⟨a, ha⟩
      · have h1 := hpath x h
        rw [show D.chart (realPt (e.sign * x)) = pt (f ((e.sign * x : ℝ) : ℂ)) from hv _ (real_cl _)] at h1
        exact ((hR.mem _).1 h1).1)
    (show f ((e.sign * 0 : ℝ) : ℂ) = G a by rw [ha]; simp) (by rw [ha']; exact lim) haa
  exact ⟨a, a', ρ, hρ⟩

/-- **One kind of pocket.** -/
theorem pocket_side {M h C T₁ e₀ : ℝ} {G : ℝ → ℂ} {W₀ : Set ℂ} {e : Side} (hL : Lane2 G M h C T₁ e₀)
    (hW : ∀ w : ℂ, (∀ t, (G t).re = w.re → e.sign * (G t).im < e.sign * w.im) → w ∈ W₀) (hWr : ∀ t, G t ∈ closure W₀) (hlook : ∀ s, ∃ A, Look G s (closure W₀) A) {f : ℂ → ℂ}
    (fW : ∀ z ∈ H, f z ∈ W₀) (fo : ∀ z ∈ H, f z ∉ range G) (fc : ContinuousOn f (closure H)) (fi : InjOn f (closure H)) (fd : DifferentiableOn ℂ f H)
    (fr : ∀ z ∈ H, 0 < (f z).re) {a a' : ℝ} {ρ : ℝ → ℝ} (hρ : N79_1RulWal.Runs (fun x : ℝ => f ((e.sign * x : ℝ) : ℂ)) G a a' ρ) {T : ℂ → ℂ → ℝ} {τ : ℂ → ℝ}
    (hT : PairLift (closure H) f T) (hτ : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (τ z))) {η : ℝ} (hη : e.sign * e₀ < e.sign * η)
    (eb : f ((-e.sign : ℝ) : ℂ) = (η : ℂ) * Complex.I) (hg : Reg (fun z => Complex.I * f z) (-e.sign) (-η))
    (h0 : Tendsto τ (𝓝[H] ((-e.sign : ℝ) : ℂ)) (𝓝 (-(π / 2)))) {x y s t : ℝ} (hx : x ∈ e.ray) (hy : y ∈ e.ray) (hxy : |x| < |y|)
    (ex : f x = G s) (ey : f y = G t) : s < t ∧ logSecants univ G s t = T x y + e.select π 0 := by
  have hG := hL.proper
  obtain ⟨x1, x2⟩ := ray_abs hx
  obtain ⟨y1, y2⟩ := ray_abs hy
  have run : ∀ {z u : ℝ}, e.sign * |z| = z → f z = G u → ρ |z| = u := fun {z u} h1 h2 => by
    have h3 : G (ρ |z|) = f ((e.sign * |z| : ℝ) : ℂ) := hρ.eq |z| (abs_nonneg z)
    rw [h1, h2] at h3; exact hG.inj h3
  have hst : s < t := by rw [← run x1 ex, ← run y1 ey]; exact hρ.mono (abs_nonneg x) (abs_nonneg y) hxy
  refine ⟨hst, ?_⟩
  obtain ⟨A, hA⟩ := hlook s
  have cast : ∀ {u v : ℝ}, u ≠ v → (u : ℂ) ≠ v := fun h h' => h (by exact_mod_cast h')
  have bx : -e.sign ≠ x := fun h' => by
    rw [← x1] at h'
    cases e
    · simp [Side.sign] at h'; linarith
    · simp [Side.sign] at h'; linarith
  have xy : y ≠ x := fun h' => hxy.ne (by rw [h'])
  have fne : (η : ℂ) * Complex.I ≠ G s := fun h' => bx (by
    have := fi (real_cl _) (real_cl x) (eb.trans (h'.trans ex.symm))
    exact_mod_cast this)
  have hP : 0 ≤ (G s).re := by
    have hb := real_bot x
    rw [← ex]
    exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ((fc _ (real_cl x)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)))
      (eventually_nhdsWithin_of_forall fun z hz => (fr z hz).le)
  obtain ⟨-, h2⟩ := look_side (σ := e.sign) hL (by cases e <;> simp [Side.sign]) hW hP hA
  obtain ⟨h3, h4⟩ := h2 η hη fne
  have real_arg : ∀ {u v : ℝ}, u < v → ((v : ℂ) - u).arg = 0 ∧ ((u : ℂ) - v).arg = π := fun {u v} h => by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub]
    exact ⟨Complex.arg_ofReal_of_nonneg (by linarith), Complex.arg_ofReal_of_neg (by linarith)⟩
  have key := view_bank (b := -e.sign) (x := x) (y := y) (t := t) fd fc (fi.mono subset_closure) hT hτ fr hg h0 hA
    (fun z hz => ⟨subset_closure (fW z hz), fun h' => fo z hz ⟨s, (show f z = G s from h').symm⟩⟩) ex bx eb ⟨h3, fne⟩ ?_ xy ey
    ⟨hWr t, fun h' => hst.ne' (hG.inj h')⟩ hst
  · rw [← key]
    congr 1
    cases e
    · have h5 : y < x := by simp only [Side.sign] at x1 y1; linarith
      rw [(real_arg h5).2]; rfl
    · have h5 : x < y := by simp only [Side.sign] at x1 y1; linarith
      rw [(real_arg h5).1]; rfl
  · rw [h4]
    cases e
    · have h5 : x < -Side.left.sign := by simp [Side.sign] at x1 ⊢; linarith
      rw [(real_arg h5).1, (real_arg h5).2]; simp [Side.sign]; ring
    · have h5 : -Side.right.sign < x := by simp [Side.sign] at x1 ⊢; linarith
      rw [(real_arg h5).1, (real_arg h5).2]; simp [Side.sign]

/-- **`PocketFitStep` holds.** -/
theorem pocket_fits (hI : I.marked) (hA : HeldPath I A false) (hP : E3.Pocket I A r D) {τ : ℂ → ℝ} (hτ : PocketTurn I D τ) :
    ∃ T : ℂ → ℂ → ℝ, Fits I A false D T τ := by
  have hH := hold_of hI hA
  have hc := cleanBank I A
  obtain ⟨y, P⟩ := hH.arm
  have Ps := P.shift (-1)
  have pl : pole ∉ (lift A r).trace := by cases r; exacts [Ps.pole, P.pole]
  obtain ⟨hv, fc, fi, fd, fS⟩ := pocket_plane pl hP
  have hs := pocket_strip hP
  have hgap := hH.gap_eq
  obtain ⟨-, hm, -, -, he, hl, hlt, hw⟩ := pocket_iff.1 hP
  obtain ⟨hτ0, -, hτ1⟩ := hτ
  set f := localCoord D.chart with hf
  -- the turn with the diagonal `τ`
  obtain ⟨T, hT, hTτ⟩ : ∃ T : ℂ → ℂ → ℝ, PairLift (closure H) f T ∧ ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (τ z)) := by
    obtain ⟨T, hT⟩ := N29_5Fin.exists_pairLift (convex_halfSpace_im_gt 0) (isOpen_lt continuous_const Complex.continuous_im)
      ⟨Complex.I, by simp⟩ subset_closure Subset.rfl fd fc fi
    obtain ⟨α, hα, hαT⟩ := diag_lift fd (fi.mono subset_closure) (N27_3Fin.pairLift_mono hT subset_closure)
    obtain ⟨k, hk⟩ := N29_13Fin.lift_const H_conn ⟨_, I_mem⟩ hτ0.1 hα.1 hτ0.2 hα.2
    refine ⟨fun z w => T z w + fullTurn * k, pairLift_turn hT k, fun z hz => ?_⟩
    rw [hk z hz]; exact (hαT z hz).add_const _
  have hτz : ∀ z ∈ H, Tendsto (T z) (𝓝[≠] z) (𝓝 (τ z)) := fun z hz => by
    refine (hTτ z hz).comp (f := fun w : ℂ => (z, w)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.prodMk continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using Ne.symm hw
  have dre : ∀ (n : ℤ) t, ((deck n ∘ ext A) t).re = (ext A t).re := fun n t => by simp [deck]
  have neg : ∀ n : ℤ, ∀ t < 0, ((deck n ∘ ext A) t).re < 0 := fun n t ht => by rw [dre, P.ext_left ht.le]; simpa using ht
  -- the bank point
  have bank : ∀ e : Side, (∀ ξ : ℝ, 0 < ξ → D.chart (realPt (-e.sign * ξ)) ∈ I.base ∧ D.chart (realPt (-e.sign * ξ)) ∉ A.trace ∪ (AnnularCut.liftShift A (-1)).trace) →
      ∃ η : ℝ, D.chart (realPt (-e.sign)) = pt ((η : ℂ) * Complex.I) ∧ f ((-e.sign : ℝ) : ℂ) = (η : ℂ) * Complex.I ∧
        Reg (fun z => Complex.I * f z) (-e.sign) (-η) ∧ Tendsto τ (𝓝[H] ((-e.sign : ℝ) : ℂ)) (𝓝 (-(π / 2))) := fun e h => by
    have arc : ∀ᶠ ξ in 𝓝 (-e.sign), D.chart (realPt ξ) ∈ I.base := by
      have : ∀ᶠ ξ in 𝓝 (-e.sign), 0 < -e.sign * ξ := by
        refine (continuous_const.mul continuous_id).continuousAt.eventually (isOpen_Ioi.mem_nhds ?_)
        cases e <;> simp [Side.sign]
      filter_upwards [this] with ξ hξ
      have h1 := (h _ hξ).1
      rwa [show -e.sign * (-e.sign * ξ) = ξ by cases e <;> simp [Side.sign]] at h1
    obtain ⟨η, e1, e2⟩ := base_reg hm hs arc
    refine ⟨η, e1, pt_emb.injective ((hv _ (real_cl _)).symm.trans e1), e2, hτ1 _ (by cases e <;> simp [Side.sign]) arc⟩
  have val : ∀ {x : ℝ} {z : ℂ}, D.chart (realPt x) = pt z → f x = z := fun {x z} h => pt_emb.injective ((hv _ (real_cl x)).symm.trans h)
  refine ⟨T, hT, hTτ, fun e x hx y' hy hxy s hs' t ht h1 h2 => ?_⟩
  obtain ⟨x1, x2⟩ := ray_abs hx
  -- a wall on the bank ray is not on the lifts
  have no : ∀ e' : Side, (∀ ξ : ℝ, 0 < ξ → D.chart (realPt (-e'.sign * ξ)) ∈ I.base ∧
      D.chart (realPt (-e'.sign * ξ)) ∉ A.trace ∪ (AnnularCut.liftShift A (-1)).trace) → e.sign = -e'.sign → False := fun e' h h' => by
    have h3 := (h |x| x2).2
    rw [← h', x1, h1] at h3
    refine h3 ?_
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs'
    cases e
    · left
      show pt (ext A s) ∈ _
      rw [N79_1RulHld.Arm.ext_mid hsI, ← P.run_pt hsI]; exact ⟨s, hsI, rfl⟩
    · right
      rw [N79_1Rul.shift_trace]
      refine ⟨A.run s, ⟨s, hsI, rfl⟩, ?_⟩
      show atInfinity (deck (-1)) (A.run s) = pt (deck (-1) (ext A s))
      rw [P.run_pt hsI, N79_1RulHld.Arm.ext_mid hsI]; rfl
  cases r
  · -- the held line moved down is on the right ray, the pocket is above it
    have hw' : ∀ ξ : ℝ, 0 < ξ → D.chart (realPt (-Side.right.sign * ξ)) ∈ I.base \ (A.trace ∪ (AnnularCut.liftShift A (-1)).trace) ∧
        D.chart (realPt (Side.right.sign * ξ)) ∈ (lift A false).trace := fun ξ hξ => by simpa [Side.sign] using hw ξ hξ
    cases e
    · exact (no .right (fun ξ hξ => (hw' ξ hξ).1) (by simp [Side.sign])).elim
    obtain ⟨C, hL⟩ := lane_arm P (-1)
    have hR := arm_reads Ps (P.range_shift (-1)).symm
    have st : (AnnularCut.liftShift A (-1)).start = pt ((deck (-1) ∘ ext A) 0) := by
      rw [Ps.start]; refine congrArg pt ?_
      simp only [Function.comp, deck, P.ext_left le_rfl]; push_cast; ring
    obtain ⟨a, a', ρ, hρ⟩ := path_runs hL.proper hR st (neg (-1)) hm hv fc fi .right he.1 hl.1 hlt fun ξ hξ => (hw' ξ hξ).2
    obtain ⟨η, b0, b1, b2, b3⟩ := bank .right fun ξ hξ => (hw' ξ hξ).1
    have hη := side_heights hH hc hP (show η ∈ N78_Mua.side D false from ⟨1, one_pos, by simpa [Side.sign] using b0⟩)
    have gU : I.gap A false ⊆ upSet (deck (-1) ∘ ext A) := fun z hz => hz.1
    exact pocket_side (e := .right) hL (fun w h => ray_up hL.proper fun t ht => by simpa [Side.sign] using h t ht)
      (fun t => (hL.proper.subset_closure_sides ⟨t, rfl⟩).1) (look_up hL.proper) (fun z hz => gU (fS z hz).1)
      (fun z hz h => by
        have h3 : f z ∈ upSet (deck (-1) ∘ ext A) ∪ downSet (deck (-1) ∘ ext A) := Or.inl (gU (fS z hz).1)
        rw [hL.proper.sides.2.2.2.1] at h3; exact h3 h) fc fi fd (fun z hz => (fS z hz).2.1) hρ hT hτz (by
        simp [Side.sign]; linarith [hη.1]) b1 b2 b3 hx hy hxy (val h1) (val h2)
  · -- the held line is on the left ray, the pocket is below it
    have hw' : ∀ ξ : ℝ, 0 < ξ → D.chart (realPt (-Side.left.sign * ξ)) ∈ I.base \ (A.trace ∪ (AnnularCut.liftShift A (-1)).trace) ∧
        D.chart (realPt (Side.left.sign * ξ)) ∈ (lift A true).trace := fun ξ hξ => by simpa [Side.sign] using hw ξ hξ
    cases e
    swap
    · exact (no .left (fun ξ hξ => (hw' ξ hξ).1) (by simp [Side.sign])).elim
    obtain ⟨C, hL⟩ := lane_arm P 0
    rw [N78_Mxs.ext_deck_zero] at hL
    have hR := arm_reads P (G := ext A) rfl
    have st : A.start = pt (ext A 0) := by
      rw [P.start]; refine congrArg pt ?_
      rw [P.ext_left le_rfl]; simp
    have neg0 := neg 0
    rw [N78_Mxs.ext_deck_zero] at neg0
    obtain ⟨a, a', ρ, hρ⟩ := path_runs hL.proper hR st neg0 hm hv fc fi .left he.1 hl.1 hlt fun ξ hξ => (hw' ξ hξ).2
    obtain ⟨η, b0, b1, b2, b3⟩ := bank .left fun ξ hξ => (hw' ξ hξ).1
    have hη := side_heights hH hc hP (show η ∈ N78_Mua.side D true from ⟨1, one_pos, by simpa [Side.sign] using b0⟩)
    have gU : I.gap A false ⊆ downSet (ext A) := fun z hz => hz.2
    exact pocket_side (e := .left) hL (fun w h => ray_down hL.proper fun t ht => by simpa [Side.sign] using h t ht)
      (fun t => (hL.proper.subset_closure_sides ⟨t, rfl⟩).2) (look_down hL.proper) (fun z hz => gU (fS z hz).1)
      (fun z hz h => by
        have h3 : f z ∈ upSet (ext A) ∪ downSet (ext A) := Or.inr (gU (fS z hz).1)
        rw [hL.proper.sides.2.2.2.1] at h3; exact h3 h) fc fi fd (fun z hz => (fS z hz).2.1) hρ hT hτz (by
        simp [Side.sign]; linarith [hη.2]) b1 b2 b3 hx hy hxy (val h1) (val h2)

theorem pocketFitStep : PocketFitStep := fun _ hI _ hA _ _ _ _ hP _ hτ => pocket_fits hI hA hP hτ

end IGBlueprint.Lib.N78_Mue
