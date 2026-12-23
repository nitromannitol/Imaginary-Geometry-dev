import IGBlueprint.Lib.N77_4StubsSide
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N77_4StubsSplit
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N6_5FinRef

/-!
77.4, first half: a second path close to the model path runs through the second ribbon between its two pockets.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair Above)

namespace IGBlueprint.Lib.N77_4StubsNear

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N77_4StubsGeom
  IGBlueprint.Lib.N77_4StubsSide
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam)
open IGBlueprint.Lib.N77_4Stubs (three continuousOn_three join_join tendsto_logit_zero tendsto_logit_one
  continuousOn_logit injOn_logit exp_lift_eq map_ofFun rev_ofFun stubs_times close_reps)

local notation "I01" => Icc (0 : ℝ) 1
local notation "ELift" => IGBlueprint.Lib.N77_4StubsSide.Lift

attribute [local instance] sphMetric sph_secondCountable

local notation "expP" => (fun w : ℂ => pt (Complex.exp w))

/-! ## The lift of a path as a clock -/

def lg (s : ℝ) : ℝ := Real.exp s / (1 + Real.exp s)

theorem lg_mem (s : ℝ) : lg s ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos s
  exact ⟨div_pos h (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem logit_lg (s : ℝ) : N29_5.logit (lg s) = s := by
  have h := Real.exp_pos s
  have e : lg s / (1 - lg s) = Real.exp s := by
    unfold lg
    have : (1 + Real.exp s) ≠ 0 := by positivity
    field_simp
    ring
  unfold N29_5.logit
  rw [e, Real.log_exp]

theorem lg_logit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : lg (N29_5.logit u) = u :=
  injOn_logit (lg_mem _) hu (logit_lg _)

theorem lg_strictMono : StrictMono lg := fun s t h => by
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  have := Real.exp_lt_exp.2 h
  unfold lg
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem lg_cont : Continuous lg :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun s =>
    (add_pos one_pos (Real.exp_pos s)).ne'

theorem lift_of (a : Passage) (X : Curve) (hl : a.line) (hX : a.packedLine.map expPacked = X) :
    ∃ ν, ELift expP (pt 0) pole a.pos X.run ν := by
  have hf := N29_5.properLine_of_line hl
  set G : ℝ → Sph := fun u => expPacked (N29_5.packedPath a.pos u) with hG
  have hmid : ∀ u ∈ Ioo (0 : ℝ) 1, G u = pt (Complex.exp (a.pos (N29_5.logit u))) := by
    intro u hu
    have h1 : N29_5.packedPath a.pos u = packed (a.pos (N29_5.logit u)) := by
      unfold N29_5.packedPath N29_5.phi
      rw [if_neg (not_le.2 hu.1), if_neg (not_le.2 hu.2)]
      exact (N29_5.packed_eq _).symm
    simp only [hG, h1, N34_3.expPacked_packed_gap]
  have h0 : G 0 = pt 0 := by
    have : N29_5.packedPath a.pos 0 = pt (-1) := by simp [N29_5.packedPath, N29_5.phi]
    simp only [hG, this, N34_3.expPacked_neg_one]
  have h1 : G 1 = pole := by
    have : N29_5.packedPath a.pos 1 = pt 1 := by
      unfold N29_5.packedPath N29_5.phi
      rw [if_neg (by norm_num), if_pos le_rfl]
    simp only [hG, this, N34_3.expPacked_one]
  have hposc : ContinuousOn (fun u => a.pos (N29_5.logit u)) (Ioo 0 1) :=
    hl.2.1.comp_continuousOn continuousOn_logit
  have hGc : ContinuousOn G I01 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst h
      have : Tendsto G (𝓝[>] 0) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[>] 0) (𝓝 0) :=
          Complex.tendsto_exp_comap_re_atBot.comp
            (tendsto_comap_iff.2 (hl.2.2.2.1.comp tendsto_logit_zero))
        refine ((OnePoint.continuous_coe.tendsto 0).comp h2).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
      have h3 : ContinuousWithinAt G (Ici 0) 0 := by
        rw [← continuousWithinAt_Ioi_iff_Ici]
        show Tendsto G (𝓝[>] 0) (𝓝 (G 0))
        rwa [h0]
      exact h3.mono Icc_subset_Ici_self
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · subst h'
      have : Tendsto G (𝓝[<] 1) (𝓝 pole) := by
        have h2 : Tendsto (fun u => Complex.exp (a.pos (N29_5.logit u))) (𝓝[<] 1) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
          exact Complex.tendsto_exp_comap_re_atTop.comp
            (tendsto_comap_iff.2 (hl.2.2.2.2.comp tendsto_logit_one))
        refine (OnePoint.tendsto_coe_infty.comp h2).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv using (hmid v hv).symm
      have h3 : ContinuousWithinAt G (Iic 1) 1 := by
        rw [← continuousWithinAt_Iio_iff_Iic]
        show Tendsto G (𝓝[<] 1) (𝓝 (G 1))
        rwa [h1]
      exact h3.mono Icc_subset_Iic_self
    have hm : u ∈ Ioo (0 : ℝ) 1 := ⟨h, h'⟩
    have h2 : ContinuousOn G (Ioo 0 1) :=
      (OnePoint.continuous_coe.comp_continuousOn (Complex.continuous_exp.comp_continuousOn hposc)).congr
        fun v hv => hmid v hv
    exact (h2.continuousAt (isOpen_Ioo.mem_nhds hm)).continuousWithinAt
  have hXG : X = Curve.ofFun G := by
    rw [← hX, N29_5.packedLine_eq]
    have hF := (N29_5.line_facts hf).1
    exact map_ofFun hF (N62_7Fin.contOn_image hF hGc)
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hGc
  have hφr := hφ.run
  rw [← hXG] at hφr
  have hne : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ c ∈ Icc x y, G c ≠ G x := by
    intro x y hx hxy hy
    by_contra hcon
    push Not at hcon
    set v := x + (y - x) / 3 with hv
    set w := x + (y - x) * (2 / 3) with hw
    have hvw : v ≤ w := by rw [hv, hw]; linarith
    have hsub : Icc v w ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨lt_of_lt_of_le (by rw [hv]; linarith) hz.1, lt_of_le_of_lt hz.2 (by rw [hw]; linarith)⟩
    have hsub' : Icc v w ⊆ Icc x y := fun z hz =>
      ⟨(show x ≤ v by rw [hv]; linarith).trans hz.1, hz.2.trans (by rw [hw]; linarith)⟩
    have hexp : ∀ z ∈ Icc v w, Complex.exp (a.pos (N29_5.logit v)) = Complex.exp (a.pos (N29_5.logit z)) := by
      intro z hz
      have h2 : G z = G v := by rw [hcon z (hsub' hz), hcon v (hsub' (left_mem_Icc.2 hvw))]
      rw [hmid z (hsub hz), hmid v (hsub (left_mem_Icc.2 hvw))] at h2
      exact (OnePoint.coe_injective h2).symm
    have h3 := exp_lift_eq (L := fun _ => a.pos (N29_5.logit v)) (M := fun z => a.pos (N29_5.logit z)) hvw
      continuousOn_const (hposc.mono hsub) hexp rfl
    have h4 := injOn_logit (hsub (left_mem_Icc.2 hvw)) (hsub (right_mem_Icc.2 hvw)) (hl.2.2.1 h3)
    rw [hv, hw] at h4
    linarith
  have hs := hφ.toClk
  have hsm : StrictMonoOn φ I01 := by
    intro x hx y hy hxy
    refine lt_of_le_of_ne (hs.mono hx hy hxy.le) fun he => ?_
    obtain ⟨c, hc, h2⟩ := hne x y hx.1 hxy hy.2
    have hc' : c ∈ I01 := ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
    refine h2 ?_
    have e1 := hφr c hc'
    have e2 := hφr x hx
    rw [← e1, ← e2]
    congr 1
    exact le_antisymm (he ▸ hs.mono hc' hy hc.2) (hs.mono hx hc' hc.1)
  have h0I : (0:ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
  have h1I : (1:ℝ) ∈ I01 := right_mem_Icc.2 zero_le_one
  have hI : ∀ s, lg s ∈ I01 := fun s => Ioo_subset_Icc_self (lg_mem s)
  have hmem : ∀ s, φ (lg s) ∈ Ioo (0 : ℝ) 1 := by
    intro s
    have h1 := hsm h0I (hI s) (lg_mem s).1
    have h2 := hsm (hI s) h1I (lg_mem s).2
    rw [hs.zero] at h1
    rw [hs.one] at h2
    exact ⟨h1, h2⟩
  refine ⟨fun s => φ (lg s), ⟨fun s t h => hsm (hI s) (hI t) (lg_strictMono h),
    hs.cont.comp_continuous lg_cont hI, hmem, fun u hu => ?_, fun s => ?_, ?_, ?_,
    N5_2Fin.continuousOn_run X⟩⟩
  · obtain ⟨v, hv, rfl⟩ := hs.surj (Ioo_subset_Icc_self hu)
    have hvo : v ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hv.1 fun h => ?_, lt_of_le_of_ne hv.2 fun h => ?_⟩
      · rw [← h, hs.zero] at hu; exact lt_irrefl _ hu.1
      · rw [h, hs.one] at hu; exact lt_irrefl _ hu.2
    exact ⟨N29_5.logit v, by simp only [lg_logit hvo]⟩
  · rw [hφr _ (hI s), hmid _ (lg_mem s), logit_lg]
  · have := hφr 0 h0I
    rwa [hs.zero, h0] at this
  · have := hφr 1 h1I
    rwa [hs.one, h1] at this

variable {Φ : ℂ → Sph} {p₀ p₁ : Sph} {a a' b : ℝ → ℂ} {run run' : ℝ → Sph} {ν ν' : ℝ → ℝ}

theorem const_offset {T : Set ℝ} (hT : IsPreconnected T) {g : ℝ → ℂ} (hg : ContinuousOn g T)
    (h : ∀ s ∈ T, ∃ k : ℤ, g s = step k) {s₀ : ℝ} (hs₀ : s₀ ∈ T) : ∀ s ∈ T, g s = g s₀ := by
  obtain ⟨k, hk⟩ := offset_const hT hg le_rfl (fun s hs => by
    obtain ⟨m, hm⟩ := h s hs
    exact ⟨m, by rw [hm, sub_self, norm_zero]; exact one_pos⟩) hs₀
  have key : ∀ s ∈ T, g s = step k := by
    intro s hs
    obtain ⟨m, hm⟩ := h s hs
    have h1 := hk s hs
    rw [hm, ← step_sub] at h1
    have h2 : m - k = 0 := step_small (h1.trans (by linarith [Real.pi_gt_three]))
    rw [hm, sub_eq_zero.1 h2]
  intro s hs
  rw [key s hs, key s₀ hs₀]

theorem _root_.IGBlueprint.Lib.N77_4StubsSide.Lift.nonconst (hΦ : Cover Φ p₀ p₁) (l : ELift Φ p₀ p₁ a run ν) (ha : ProperLine a)
    (c d : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) : ∃ z ∈ Icc c d, run z ≠ run c := by
  by_contra h
  push Not at h
  obtain ⟨s1, h1⟩ := l.surj (c + (d - c) / 3) ⟨by linarith, by linarith⟩
  obtain ⟨s2, h2⟩ := l.surj (c + (d - c) * (2 / 3)) ⟨by linarith, by linarith⟩
  have h12 : s1 < s2 := l.mono.lt_iff_lt.1 (by rw [h1, h2]; linarith)
  have hrun : ∀ s ∈ Icc s1 s2, Φ (a s1) = Φ (a s) := by
    intro s hs
    have key : ∀ t ∈ Icc s1 s2, run (ν t) = run c := by
      intro t ht
      have m1 := l.mono.monotone ht.1
      have m2 := l.mono.monotone ht.2
      rw [h1] at m1
      rw [h2] at m2
      exact h _ ⟨by linarith, by linarith⟩
    rw [← l.eq, ← l.eq, key s hs, key s1 (left_mem_Icc.2 h12.le)]
  have := const_offset (g := fun s => a s - a s1) isPreconnected_Icc
    (ha.cont.sub continuous_const).continuousOn (fun s hs => by
      obtain ⟨k, hk⟩ := (hΦ.fib _ _).1 (hrun s hs)
      exact ⟨k, by rw [hk]; ring⟩) (left_mem_Icc.2 h12.le) s2 (right_mem_Icc.2 h12.le)
  rw [sub_self, sub_eq_zero] at this
  exact h12.ne' (ha.inj this)

theorem _root_.IGBlueprint.Lib.N77_4StubsSide.Lift.shift (hΦ : Cover Φ p₀ p₁) (l : ELift Φ p₀ p₁ a run ν) (j : ℤ) :
    ELift Φ p₀ p₁ (sh j a) run ν :=
  ⟨l.mono, l.cont, l.mem, l.surj, fun s => (l.eq s).trans (hΦ.add _ j).symm, l.zero, l.one,
    l.contOn⟩

def mir (f : ℝ → ℂ) : ℝ → ℂ := fun t => -f (-t)

theorem _root_.IGBlueprint.Lib.N77_4StubsSide.Lift.mirror (l : ELift Φ p₀ p₁ a run ν) :
    ELift (fun w => Φ (-w)) p₁ p₀ (mir a) (fun u => run (1 - u)) (fun s => 1 - ν (-s)) where
  mono s t h := by
    have := l.mono (neg_lt_neg h)
    linarith
  cont := continuous_const.sub (l.cont.comp continuous_neg)
  mem s := ⟨by linarith [(l.mem (-s)).2], by linarith [(l.mem (-s)).1]⟩
  surj u hu := by
    obtain ⟨s, hs⟩ := l.surj (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ⟨-s, by simp only [neg_neg, hs]; ring⟩
  eq s := by
    show run (1 - (1 - ν (-s))) = Φ (- -a (-s))
    rw [sub_sub_cancel, neg_neg, l.eq]
  zero := by show run (1 - 0) = p₁; rw [sub_zero, l.one]
  one := by show run (1 - 1) = p₀; rw [sub_self, l.zero]
  contOn := l.contOn.comp (continuous_const.sub continuous_id).continuousOn fun u hu => by
    show (0:ℝ) ≤ 1 - u ∧ 1 - u ≤ 1
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

theorem proper_mir {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine (mir f) where
  cont := (hf.cont.comp continuous_neg).neg
  inj s t h := neg_injective (hf.inj (neg_injective h))
  lo := by
    refine (tendsto_neg_atTop_atBot.comp (hf.hi.comp tendsto_neg_atBot_atTop)).congr fun t => ?_
    simp [mir]
  hi := by
    refine (tendsto_neg_atBot_atTop.comp (hf.lo.comp tendsto_neg_atTop_atBot)).congr fun t => ?_
    simp [mir]

theorem mem_range_mir {f : ℝ → ℂ} {z : ℂ} : z ∈ range (mir f) ↔ -z ∈ range f := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨-t, by simp [mir]⟩
  · rintro ⟨t, ht⟩
    exact ⟨-t, by simp [mir, ht]⟩

theorem neg_comp {F G : Set ℂ} (hFG : ∀ z ∈ F, -z ∈ G) {x z : ℂ} (h : z ∈ connectedComponentIn F x) :
    -z ∈ connectedComponentIn G (-x) := by
  have hx : x ∈ F := connectedComponentIn_nonempty_iff.1 ⟨z, h⟩
  refine (isPreconnected_connectedComponentIn.image Neg.neg
    continuous_neg.continuousOn).subset_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ ⟨z, h, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hFG _ (connectedComponentIn_subset _ _ hy)

theorem upSet_mir (f : ℝ → ℂ) : upSet (mir f) = (Homeomorph.neg ℂ) ⁻¹' downSet f := by
  ext z
  show (∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range (mir f))ᶜ (y * I)) ↔
    ∀ᶠ y : ℝ in atBot, -z ∈ connectedComponentIn (range f)ᶜ (y * I)
  rw [← Filter.map_neg_atTop, eventually_map]
  refine eventually_congr (Eventually.of_forall fun y => ?_)
  have e : ((-y : ℝ) : ℂ) * I = -((y : ℂ) * I) := by push_cast; ring
  rw [e]
  constructor
  · exact neg_comp (F := (range (mir f))ᶜ) (G := (range f)ᶜ) fun w hw hc => hw (mem_range_mir.2 hc)
  · intro h
    have := neg_comp (F := (range f)ᶜ) (G := (range (mir f))ᶜ)
      (fun w hw hc => hw (by simpa using mem_range_mir.1 hc)) h
    rwa [neg_neg, neg_neg] at this

theorem strand_mir (S : Strand a b) : Strand (mir (sh 1 a)) (mir b) where
  pa := proper_mir (proper_sh S.pa 1)
  pb := proper_mir S.pb
  lo := by
    rintro _ ⟨t, rfl⟩
    rw [upSet_mir, ← Homeomorph.preimage_closure]
    show - -b (-t) ∈ closure (downSet (sh 1 a))
    rw [neg_neg]
    exact S.down _
  hi := by
    have e : sh 1 (mir (sh 1 a)) = mir a := by
      funext t; simp only [sh, mir]; ring
    rw [e]
    rintro _ ⟨t, rfl⟩
    rw [upSet_mir, ← Homeomorph.preimage_closure]
    show - -a (-t) ∈ closure (downSet b)
    rw [neg_neg]
    exact Above.dual S.pa S.pb S.lo (mem_range_self _)
  off t₁ t₂ h := by
    obtain ⟨t, ht, h1, h2⟩ := S.off (-t₂) (-t₁) (neg_lt_neg h)
    refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_⟩
    · rw [mem_range_mir]
      simpa [mir] using h2
    · have e : sh 1 (mir (sh 1 a)) = mir a := by
        funext t; simp only [sh, mir]; ring
      rw [e, mem_range_mir]
      simpa [mir] using h1

theorem strand_sh (S : Strand a b) (j : ℤ) : Strand (sh j a) (sh j b) := by
  have hup : ∀ f : ℝ → ℂ, ∀ z, z + step j ∈ closure (upSet (sh j f)) ↔ z ∈ closure (upSet f) := by
    intro f z
    have e : upSet (sh j f) = (Homeomorph.addRight (-step j)) ⁻¹' upSet f := by
      ext p
      rw [upSet_sh, mem_preimage, sub_eq_add_neg]
      rfl
    rw [e, ← Homeomorph.preimage_closure, mem_preimage]
    show z + step j + -step j ∈ closure (upSet f) ↔ _
    rw [add_neg_cancel_right]
  have hsh : sh 1 (sh j a) = sh j (sh 1 a) := by
    funext t; simp only [sh]; ring
  have hr : ∀ f : ℝ → ℂ, ∀ z, z + step j ∈ range (sh j f) ↔ z ∈ range f := by
    intro f z
    rw [mem_range_sh, add_sub_cancel_right]
  refine ⟨proper_sh S.pa j, proper_sh S.pb j, ?_, ?_, fun t₁ t₂ h => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (hup a (b t)).2 (S.lo (mem_range_self _))
  · rw [hsh]
    rintro _ ⟨t, rfl⟩
    exact (hup b (sh 1 a t)).2 (S.hi (mem_range_self _))
  · obtain ⟨t, ht, h1, h2⟩ := S.off t₁ t₂ h
    refine ⟨t, ht, fun hc => h1 ((hr a (b t)).1 hc), ?_⟩
    rw [hsh]
    exact fun hc => h2 ((hr (sh 1 a) (b t)).1 hc)

/-! ## The order of the two lifts -/

/-- The two paths have logarithmic lines which are ordered and share no arc. -/
def Lifted (X Y : Curve) : Prop :=
  ∃ p q : Passage, p.line ∧ p.packedLine.map expPacked = X ∧ q.line ∧
    q.packedLine.map expPacked = Y ∧ range q.pos ⊆ closure p.above ∧
    range (sh 1 p.pos) ⊆ closure q.above ∧ ¬p.sharedAny q ∧
    ¬q.sharedAny {p with pos := sh 1 p.pos}

theorem piece_in {w q : ℝ → ℂ} (hw : ProperLine w) (hq : Continuous q) (hqi : Function.Injective q)
    {s u : ℝ} (hsu : s ≠ u) (hmem : ∀ y ∈ uIcc s u, q y ∈ range w) :
    Function.invFun w (q s) ≠ Function.invFun w (q u) ∧
    Curve.ofFun (fun x => pt (w (Function.invFun w (q s) +
      (Function.invFun w (q u) - Function.invFun w (q s)) * x))) =
    Curve.ofFun (fun x => pt (q (s + (u - s) * x))) := by
  set h : ℝ → ℝ := fun y => Function.invFun w (q y) with hh
  have hwh : ∀ y ∈ uIcc s u, w (h y) = q y := fun y hy => Function.invFun_eq (hmem y hy)
  have hcl : IsClosedEmbedding w := by
    have hp : IsProperMap w := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨hw.cont, ?_⟩
      rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded,
        cocompact_eq_atBot_atTop, tendsto_sup]
      exact ⟨tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (w t))
          (tendsto_abs_atBot_atTop.comp hw.lo),
        tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (w t))
          (tendsto_abs_atTop_atTop.comp hw.hi)⟩
    exact IsClosedEmbedding.of_continuous_injective_isClosedMap hw.cont hw.inj hp.isClosedMap
  have hhc : ContinuousOn h (uIcc s u) := by
    refine hcl.isInducing.continuousOn_iff.2 (hq.continuousOn.congr fun y hy => ?_)
    exact hwh y hy
  have hne : h s ≠ h u := fun e => hsu (hqi (by
    rw [← hwh s left_mem_uIcc, ← hwh u right_mem_uIcc, e]))
  refine ⟨hne, ?_⟩
  have hm : ∀ x ∈ I01, s + (u - s) * x ∈ uIcc s u := by
    intro x hx
    have := (convex_uIcc s u).lineMap_mem left_mem_uIcc right_mem_uIcc hx
    rwa [AffineMap.lineMap_apply_ring', mul_comm, add_comm] at this
  set φ : ℝ → ℝ := fun x => (h (s + (u - s) * x) - h s) / (h u - h s) with hφ
  have hd : h u - h s ≠ 0 := sub_ne_zero.2 hne.symm
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1 : φ 1 = 1 := by simp only [hφ, mul_one, add_sub_cancel]; exact div_self hd
  have hφc : ContinuousOn φ I01 :=
    ((hhc.comp (by fun_prop : Continuous fun x : ℝ => s + (u - s) * x).continuousOn hm).sub
      continuousOn_const).div_const _
  have hφi : InjOn φ I01 := by
    intro x hx y hy e
    have e1 : h (s + (u - s) * x) = h (s + (u - s) * y) := by
      simp only [hφ] at e
      rw [div_left_inj' hd] at e
      linarith
    have e2 : q (s + (u - s) * x) = q (s + (u - s) * y) := by
      rw [← hwh _ (hm x hx), ← hwh _ (hm y hy), e1]
    have e3 := hqi e2
    exact mul_left_cancel₀ (sub_ne_zero.2 hsu.symm) (by linarith)
  have hsm : StrictMonoOn φ I01 :=
    hφc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact zero_le_one) hφi
  refine (ofFun_reparam (g := fun x => pt (w (h s + (h u - h s) * x)))
    (f := fun x => pt (q (s + (u - s) * x))) (φ := φ) ?_ ⟨hsm.monotoneOn, fun x hx => ?_, ?_⟩
    fun x hx => ?_).symm
  · exact (OnePoint.continuous_coe.comp (hw.cont.comp (by fun_prop))).continuousOn
  · constructor
    · rw [← h0]; exact hsm.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1
    · rw [← h1]; exact hsm.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2
  · have := intermediate_value_Icc (zero_le_one' ℝ) hφc
    rwa [h0, h1] at this
  · show pt (w (h s + (h u - h s) * φ x)) = pt (q (s + (u - s) * x))
    have e : h s + (h u - h s) * φ x = h (s + (u - s) * x) := by
      simp only [hφ]
      rw [mul_div_cancel₀ _ hd, add_sub_cancel]
    rw [e, hwh _ (hm x hx)]

theorem strand_of {p q : Passage} (hp : p.line) (hq : q.line)
    (h1 : range q.pos ⊆ closure p.above) (h2 : range (sh 1 p.pos) ⊆ closure q.above)
    (h3 : ¬p.sharedAny q) (h4 : ¬q.sharedAny {p with pos := sh 1 p.pos}) :
    Strand p.pos q.pos := by
  have pa := N29_5.properLine_of_line hp
  have pb := N29_5.properLine_of_line hq
  have pc := proper_sh pa 1
  refine ⟨pa, pb, h1, h2, fun t₁ t₂ h12 => ?_⟩
  by_contra hcon
  push Not at hcon
  have key : ∃ s u, s < u ∧ ((∀ y ∈ Icc s u, q.pos y ∈ range p.pos) ∨
      ∀ y ∈ Icc s u, q.pos y ∈ range (sh 1 p.pos)) := by
    by_cases h : ∀ t ∈ Ioo t₁ t₂, q.pos t ∈ range p.pos
    · refine ⟨t₁ + (t₂ - t₁) / 3, t₁ + (t₂ - t₁) * (2 / 3), by linarith, Or.inl fun y hy => ?_⟩
      exact h y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    push Not at h
    obtain ⟨t, ht, hnot⟩ := h
    have hC : IsClosed (range p.pos) := by
      have e : range p.pos = ⋃ n : ℕ, p.pos '' Iic (n : ℝ) := by
        refine subset_antisymm ?_ (iUnion_subset fun n => image_subset_range _ _)
        rintro _ ⟨s, rfl⟩
        obtain ⟨n, hn⟩ := exists_nat_ge s
        exact mem_iUnion.2 ⟨n, s, hn, rfl⟩
      refine isClosed_of_closure_subset fun z hz => ?_
      obtain ⟨T, hT⟩ := eventually_atTop.1 (pa.hi.eventually_gt_atTop (z.re + 1))
      have : z ∈ closure (p.pos '' Iic T) := by
        refine mem_closure_iff.2 fun U hU hzU => ?_
        obtain ⟨w, ⟨hwU, hwB⟩, s, rfl⟩ := mem_closure_iff.1 hz (U ∩ ball z 1)
          (hU.inter isOpen_ball) ⟨hzU, mem_ball_self one_pos⟩
        refine ⟨_, hwU, s, ?_, rfl⟩
        by_contra hc
        have h5 := hT s (not_le.1 hc).le
        have h6 := abs_le.1 (Complex.abs_re_le_norm (p.pos s - z))
        rw [mem_ball, dist_eq_norm] at hwB
        rw [sub_re] at h6
        simp only [Function.comp] at h5
        linarith [h6.2]
      exact image_subset_range _ _ ((isClosed_image_Iic pa T).closure_subset this)
    have hopen : IsOpen (q.pos ⁻¹' (range p.pos)ᶜ ∩ Ioo t₁ t₂) :=
      (hC.isOpen_compl.preimage pb.cont).inter isOpen_Ioo
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen t ⟨hnot, ht⟩
    refine ⟨t, t + ρ / 2, by linarith, Or.inr fun y hy => ?_⟩
    have hy' : y ∈ ball t ρ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    have h5 := hball hy'
    by_contra hc
    exact hc (hcon y h5.2 h5.1)
  obtain ⟨s, u, hsu, h | h⟩ := key
  · have hm : ∀ y ∈ uIcc s u, q.pos y ∈ range p.pos := by rwa [uIcc_of_le hsu.le]
    obtain ⟨hne, e⟩ := piece_in pa pb.cont pb.inj hsu.ne hm
    obtain ⟨-, e'⟩ := piece_in pa pb.cont pb.inj hsu.ne' (by rwa [uIcc_comm])
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h3 ⟨_, hp.1 ▸ mem_univ _, _, hp.1 ▸ mem_univ _, s, hq.1 ▸ mem_univ _, u,
        hq.1 ▸ mem_univ _, hlt, hsu.ne, e⟩
    · exact h3 ⟨_, hp.1 ▸ mem_univ _, _, hp.1 ▸ mem_univ _, u, hq.1 ▸ mem_univ _, s,
        hq.1 ▸ mem_univ _, hlt, hsu.ne', e'⟩
  · have hm : ∀ y ∈ uIcc s u, q.pos y ∈ range (sh 1 p.pos) := by rwa [uIcc_of_le hsu.le]
    obtain ⟨hne, e⟩ := piece_in pc pb.cont pb.inj hsu.ne hm
    exact h4 ⟨s, hq.1 ▸ mem_univ _, u, hq.1 ▸ mem_univ _, _, hp.1 ▸ mem_univ _, _,
      hp.1 ▸ mem_univ _, hsu, hne, e.symm⟩

theorem Lifted.data {X Y : Curve} (h : Lifted X Y) : ∃ (p q : ℝ → ℂ) (ν μ : ℝ → ℝ), Strand p q ∧
    ELift expP (pt 0) pole p X.run ν ∧ ELift expP (pt 0) pole q Y.run μ := by
  obtain ⟨p, q, hp, hX, hq, hY, h1, h2, h3, h4⟩ := h
  obtain ⟨ν, l⟩ := lift_of p X hp hX
  obtain ⟨μ, m⟩ := lift_of q Y hq hY
  exact ⟨p.pos, q.pos, ν, μ, strand_of hp hq h1 h2 h3 h4, l, m⟩

/-! ## The correspondence of two lifts of one stub -/

theorem corr (hΦ : Cover Φ p₀ p₁) (l : ELift Φ p₀ p₁ a run ν) (l' : ELift Φ p₀ p₁ a' run' ν')
    (ha : ProperLine a) (ha' : ProperLine a') {sA sA' : ℝ}
    (h : Curve.ofFun (fun u => run (ν sA * u)) = Curve.ofFun (fun u => run' (ν' sA' * u))) :
    ∃ (g : ℝ → ℝ) (k : ℤ), StrictMonoOn g (Iic sA') ∧ g '' Iic sA' = Iic sA ∧
      ∀ s ≤ sA', a (g s) = a' s + step k := by
  have h0I : (0:ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
  have h1I : (1:ℝ) ∈ I01 := right_mem_Icc.2 zero_le_one
  have clock : ∀ {c : ℝ → ℂ} {f : ℝ → Sph} {μ : ℝ → ℝ} (m : ELift Φ p₀ p₁ c f μ)
      (_ : ProperLine c) (s : ℝ), ∃ φ : ℝ → ℝ, ∃ e : unitInterval ≃o unitInterval,
      (∀ u : unitInterval, (e u : ℝ) = φ u) ∧
      ∀ u ∈ I01, (Curve.ofFun fun u => f (μ s * u)).run (φ u) = f (μ s * u) := by
    intro c f μ m hc s
    have ht := m.mem s
    have hmaps : MapsTo (fun u => μ s * u) I01 I01 := fun u hu =>
      ⟨mul_nonneg ht.1.le hu.1, mul_le_one₀ ht.2.le hu.1 hu.2⟩
    have hF : ContinuousOn (fun u => f (μ s * u)) I01 :=
      m.contOn.comp (by fun_prop : Continuous fun u : ℝ => μ s * u).continuousOn hmaps
    obtain ⟨φ, hφ⟩ := exists_clocked hF
    have hsm : StrictMonoOn φ I01 := by
      refine hφ.strict fun x y hx hxy hy => ?_
      obtain ⟨z, hz, hne⟩ := m.nonconst hΦ hc (μ s * x) (μ s * y) (mul_nonneg ht.1.le hx)
        (mul_lt_mul_of_pos_left hxy ht.1) (hmaps ⟨(hx.trans hxy.le), hy⟩).2
      have e : μ s * (z / μ s) = z := mul_div_cancel₀ _ ht.1.ne'
      refine ⟨z / μ s, ⟨(le_div_iff₀' ht.1).2 hz.1, (div_le_iff₀' ht.1).2 hz.2⟩, ?_⟩
      show f (μ s * (z / μ s)) ≠ f (μ s * x)
      rwa [e]
    let ψ : unitInterval → unitInterval := fun u => ⟨φ u, hφ.maps u.2⟩
    have hψm : StrictMono ψ := fun x y hxy => hsm x.2 y.2 hxy
    have hψs : Function.Surjective ψ := fun y => by
      obtain ⟨x, hx, e⟩ := hφ.surj y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    exact ⟨φ, StrictMono.orderIsoOfSurjective ψ hψm hψs, fun u => rfl, hφ.run⟩
  obtain ⟨φ, e, he, hr⟩ := clock l ha sA
  obtain ⟨φ', e', he', hr'⟩ := clock l' ha' sA'
  set χ : unitInterval ≃o unitInterval := e'.trans e.symm with hχ
  set t := ν sA with ht
  set t' := ν' sA' with ht'
  have ht0 := (l.mem sA).1
  have ht1 := (l.mem sA).2
  have ht0' := (l'.mem sA').1
  rw [← ht] at ht0 ht1
  rw [← ht'] at ht0'
  have hF : ∀ u : unitInterval, run (t * (χ u : ℝ)) = run' (t' * (u : ℝ)) := by
    intro u
    have e1 := hr _ (χ u).2
    rw [← he] at e1
    have e2 : e (χ u) = e' u := e.apply_symm_apply _
    rw [e2, he', h, hr' _ u.2] at e1
    exact e1.symm
  have hbot : χ 0 = 0 := by
    have : (⊥ : unitInterval) = 0 := rfl
    rw [← this]; exact χ.map_bot
  have htop : χ 1 = 1 := by
    have : (⊤ : unitInterval) = 1 := rfl
    rw [← this]; exact χ.map_top
  set ψ : ℝ → ℝ := fun x => (χ (projIcc 0 1 zero_le_one x) : ℝ) with hψ
  have hψc : Continuous ψ := continuous_subtype_val.comp (χ.continuous.comp continuous_projIcc)
  have hψpos : ∀ x, 0 < x → x ≤ 1 → 0 < ψ x ∧ ψ x ≤ 1 := by
    intro x hx0 hx1
    refine ⟨?_, (χ _).2.2⟩
    have h2 : (0 : unitInterval) < projIcc 0 1 zero_le_one x := by
      rw [projIcc_of_mem _ (⟨hx0.le, hx1⟩ : x ∈ I01)]
      exact hx0
    have := χ.strictMono h2
    rw [hbot] at this
    exact this
  have hpar : ∀ s ≤ sA', 0 < ν' s / t' ∧ ν' s / t' ≤ 1 := by
    intro s hs
    refine ⟨div_pos (l'.mem s).1 ht0', (div_le_one ht0').2 ?_⟩
    rw [ht']; exact l'.mono.monotone hs
  have htar : ∀ s ≤ sA', t * ψ (ν' s / t') ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hψpos _ (hpar s hs).1 (hpar s hs).2
    exact ⟨mul_pos ht0 h1, lt_of_le_of_lt (mul_le_of_le_one_right ht0.le h2) ht1⟩
  set g : ℝ → ℝ := fun s => Function.invFun ν (t * ψ (ν' s / t')) with hg
  have hνg : ∀ s ≤ sA', ν (g s) = t * ψ (ν' s / t') := fun s hs =>
    Function.invFun_eq (l.surj _ (htar s hs))
  have hgm : StrictMonoOn g (Iic sA') := by
    intro x hx y hy hxy
    refine l.mono.lt_iff_lt.1 ?_
    rw [hνg x hx, hνg y hy]
    refine mul_lt_mul_of_pos_left ?_ ht0
    have h2 : projIcc 0 1 zero_le_one (ν' x / t') < projIcc 0 1 zero_le_one (ν' y / t') := by
      rw [projIcc_of_mem _ (⟨(hpar x hx).1.le, (hpar x hx).2⟩ : ν' x / t' ∈ I01),
        projIcc_of_mem _ (⟨(hpar y hy).1.le, (hpar y hy).2⟩ : ν' y / t' ∈ I01)]
      exact div_lt_div_of_pos_right (l'.mono hxy) ht0'
    exact χ.strictMono h2
  have hgi : g '' Iic sA' = Iic sA := by
    refine subset_antisymm ?_ fun r hr1 => ?_
    · rintro _ ⟨s, hs, rfl⟩
      refine l.mono.le_iff_le.1 ?_
      rw [hνg s hs, ← ht]
      exact mul_le_of_le_one_right ht0.le (hψpos _ (hpar s hs).1 (hpar s hs).2).2
    · have hv0 : 0 < ν r / t := div_pos (l.mem r).1 ht0
      have hv1 : ν r / t ≤ 1 := (div_le_one ht0).2 (by rw [ht]; exact l.mono.monotone hr1)
      set v : unitInterval := ⟨ν r / t, hv0.le, hv1⟩ with hv
      set u := χ.symm v with hu
      have hu0 : (0:ℝ) < u := by
        have h2 : (0 : unitInterval) < v := hv0
        have := χ.symm.strictMono h2
        rw [show χ.symm 0 = 0 from χ.symm_apply_eq.2 hbot.symm] at this
        exact this
      have hu1 : (u:ℝ) ≤ 1 := u.2.2
      obtain ⟨s, hs⟩ := l'.surj (t' * u) ⟨mul_pos ht0' hu0,
        lt_of_le_of_lt (mul_le_of_le_one_right ht0'.le hu1) (by rw [ht']; exact (l'.mem sA').2)⟩
      have hsA : s ≤ sA' := by
        refine l'.mono.le_iff_le.1 ?_
        rw [hs, ← ht']
        exact mul_le_of_le_one_right ht0'.le hu1
      refine ⟨s, hsA, l.mono.injective ?_⟩
      have e1 : ν' s / t' = u := by rw [hs, mul_div_cancel_left₀ _ ht0'.ne']
      have e2 : ψ (u : ℝ) = ν r / t := by
        simp only [hψ, projIcc_val]
        rw [hu, χ.apply_symm_apply]
      rw [hνg s hsA, e1, e2, mul_div_cancel₀ _ ht0.ne']
  have hgc : ContinuousOn g (Iic sA') := by
    have hemb : IsEmbedding ν := by
      refine l.mono.isEmbedding_of_ordConnected ?_
      have e1 : range ν = Ioo 0 1 :=
        subset_antisymm (range_subset_iff.2 l.mem) fun u hu => l.surj u hu
      rw [e1]; exact ordConnected_Ioo
    refine hemb.isInducing.continuousOn_iff.2 ?_
    refine (show Continuous fun s => t * ψ (ν' s / t') from
      continuous_const.mul (hψc.comp (l'.cont.div_const _))).continuousOn.congr fun s hs => ?_
    exact hνg s hs
  have hΦg : ∀ s ≤ sA', Φ (a' s) = Φ (a (g s)) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hpar s hs
    have h3 := hF ⟨ν' s / t', h1.le, h2⟩
    have e1 : (χ ⟨ν' s / t', h1.le, h2⟩ : ℝ) = ψ (ν' s / t') := by
      simp only [hψ]
      rw [projIcc_of_mem _ (⟨h1.le, h2⟩ : ν' s / t' ∈ I01)]
    rw [e1, ← hνg s hs] at h3
    simp only at h3
    rw [mul_div_cancel₀ _ ht0'.ne', l.eq, l'.eq] at h3
    exact h3.symm
  have hdiff : ∀ s ∈ Iic sA', ∃ k : ℤ, a (g s) - a' s = step k := by
    intro s hs
    obtain ⟨k, hk⟩ := (hΦ.fib _ _).1 (hΦg s hs)
    exact ⟨k, by rw [hk]; ring⟩
  have hcon := const_offset (g := fun s => a (g s) - a' s) isPreconnected_Iic
    ((ha.cont.comp_continuousOn hgc).sub ha'.cont.continuousOn) hdiff (self_mem_Iic (a := sA'))
  obtain ⟨k, hk⟩ := hdiff sA' self_mem_Iic
  refine ⟨g, k, hgm, hgi, fun s hs => ?_⟩
  have h5 : a (g s) - a' s = a (g sA') - a' sA' := hcon s hs
  rw [hk] at h5
  rw [← h5]; ring

/-! ## The walls of the model -/

theorem walls (hΦ : Cover Φ p₀ p₁) (l : ELift Φ p₀ p₁ a run ν) {K : Set Sph} {sA : ℝ}
    (hK : K = run '' Icc 0 (ν sA)) (hout : ∀ u ∈ Ioc (ν sA) 1, run u ∉ K) :
    (∀ s, Φ (a s) ∈ K ↔ s ≤ sA) ∧ ∀ w, Φ w ∈ K ↔ ∃ k : ℤ, w - step k ∈ a '' Iic sA := by
  have hin : ∀ s ≤ sA, Φ (a s) ∈ K := by
    intro s hs
    rw [hK, ← l.eq]
    exact mem_image_of_mem _ ⟨(l.mem s).1.le, l.mono.monotone hs⟩
  refine ⟨fun s => ⟨fun h => ?_, hin s⟩, fun w => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hc
    refine hout (ν s) ⟨l.mono (not_le.1 hc), (l.mem s).2.le⟩ ?_
    rwa [l.eq]
  · rw [hK] at h
    obtain ⟨u, hu, e⟩ := h
    have hu0 : 0 < u := by
      refine lt_of_le_of_ne hu.1 fun h0 => (hΦ.ne w).1 ?_
      rw [← e, ← h0, l.zero]
    obtain ⟨s, hs⟩ := l.surj u ⟨hu0, hu.2.trans_lt (l.mem sA).2⟩
    have hsA : s ≤ sA := l.mono.le_iff_le.1 (hs ▸ hu.2)
    rw [← hs, l.eq] at e
    obtain ⟨k, hk⟩ := (hΦ.fib _ _).1 e
    exact ⟨k, s, hsA, by rw [hk]; ring⟩
  · rintro ⟨k, s, hs, e⟩
    have : w = a s + step k := by rw [e]; ring
    rw [this, hΦ.add]
    exact hin s hs

/-! ## The second path -/

theorem clock3 {P Q R : Curve} (h1 : P.finish = Q.start) (h2 : Q.finish = R.start) :
    ∃ φ, Clk φ ∧ ∀ v ∈ I01, ((P.join Q).join R).run (φ v) = three P Q R v := by
  obtain ⟨φ, hφ⟩ := exists_clocked (continuousOn_three h1 h2)
  have hr := hφ.run
  rw [← join_join h1 h2] at hr
  exact ⟨φ, hφ.toClk, hr⟩

theorem three_l (P Q R : Curve) {v : ℝ} (h : v ≤ 1 / 3) : three P Q R v = P.run (3 * v) := by
  unfold three
  rw [if_pos h]

theorem three_m (P Q R : Curve) {v : ℝ} (h1 : 1 / 3 < v) (h2 : v ≤ 2 / 3) :
    three P Q R v = Q.run (3 * v - 1) := by
  unfold three
  rw [if_neg (not_le.2 h1), if_pos h2]

theorem three_r (P Q R : Curve) {v : ℝ} (h : 2 / 3 < v) : three P Q R v = R.run (3 * v - 2) := by
  unfold three
  rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 h)]

theorem run_open (c : Curve) {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) : c.run x ∈ c.openTrace :=
  mem_image_of_mem _ h

theorem run_trace (c : Curve) {x : ℝ} (h : x ∈ I01) : c.run x ∈ c.trace :=
  mem_image_of_mem _ h

theorem near_second (A D β γ E F : Curve) (Bin Cin flanks : Set Sph)
    (hdis : Disjoint (connectedComponentIn A.traceᶜ pole)ᶜ (connectedComponentIn D.traceᶜ (pt 0))ᶜ)
    (hβ0 : β.start = A.finish) (hβ1 : β.finish = D.start) (hβ : β.openTrace ⊆ Bin)
    (hBin : Disjoint Bin (A.trace ∪ D.trace))
    (hγ : γ.openTrace ⊆ Cin) (hCo : IsOpen Cin) (hCin : Disjoint Cin (A.trace ∪ D.trace))
    (hfl : ∀ q ∈ closure Cin, q ∈ A.trace ∪ D.trace → q ∈ flanks)
    {ε : ℝ} (hε : 0 < ε)
    (hs0 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      connectedComponentIn (sBall γ.start ε \ (A.trace ∪ D.trace)) (γ.run t) ⊆ Cin)
    (hs1 : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      connectedComponentIn (sBall γ.finish ε \ (A.trace ∪ D.trace)) (γ.run t) ⊆ Cin)
    (hEf : E.trace ⊆ (connectedComponentIn A.traceᶜ pole)ᶜ)
    (hFf : F.trace ⊆ (connectedComponentIn D.traceᶜ (pt 0))ᶜ)
    (hEγ : E.finish = γ.start) (hFγ : F.start = γ.finish)
    (mA : A.Prefix ((A.join β).join D)) (mD : D.rev.Prefix ((A.join β).join D).rev)
    (mvA : ((A.join β).join D).visits A.finish = 1) (mvD : ((A.join β).join D).visits D.start = 1)
    (mAY : A.finish ∉ ((E.join γ).join F).trace) (mDY : D.start ∉ ((E.join γ).join F).trace)
    (mL : Lifted ((A.join β).join D) ((E.join γ).join F)) :
    ∃ r > 0, ∀ X Y : Curve, A.Prefix X → D.rev.Prefix X.rev → X.visits A.finish = 1 →
      X.visits D.start = 1 → Lifted X Y → ((E.join γ).join F).fd Y < r →
      let L := sSup (Y.times γ.start)
      let T := Y.firstTime {γ.finish}
      (Y.part L T).start = γ.start ∧ (Y.part L T).finish = γ.finish ∧
        (Y.part L T).openTrace ⊆ Cin ∪ flanks ∧
        (Y.part 0 L).trace ⊆ (connectedComponentIn A.traceᶜ pole)ᶜ ∧
        (Y.part T 1).trace ⊆ (connectedComponentIn D.traceᶜ (pt 0))ᶜ := by
  set Xm := (A.join β).join D with hXm
  set Ym := (E.join γ).join F with hYm
  set ΩA := connectedComponentIn A.traceᶜ pole with hΩA
  set ΩD := connectedComponentIn D.traceᶜ (pt 0) with hΩD
  have h0I : (0:ℝ) ∈ I01 := left_mem_Icc.2 zero_le_one
  have h1I : (1:ℝ) ∈ I01 := right_mem_Icc.2 zero_le_one
  have hAc : IsClosed A.trace := (N19_2.isCompact_trace A).isClosed
  have hDc : IsClosed D.trace := (N19_2.isCompact_trace D).isClosed
  have hAf : A.trace ⊆ ΩAᶜ := fun x hx hc => connectedComponentIn_subset A.traceᶜ pole hc hx
  have hDf : D.trace ⊆ ΩDᶜ := fun x hx hc => connectedComponentIn_subset D.traceᶜ (pt 0) hc hx
  have hAD : Disjoint A.trace D.trace := hdis.mono hAf hDf
  have hrr : D.rev.rev = D := N6_5Fin.rev_rev D
  obtain ⟨p', q', νm, μm, sM, lXm, lYm⟩ := mL.data
  -- the ends of the second model
  set e := γ.start with he
  set f := γ.finish with hf
  have hγc := N5_2Fin.continuousOn_run γ
  have hγo : IsPreconnected γ.openTrace :=
    isPreconnected_Ioo.image _ (hγc.mono Ioo_subset_Icc_self)
  have hγcl : ∀ x ∈ I01, γ.run x ∈ closure γ.openTrace := by
    intro x hx
    have h1 : x ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hx
    exact ((hγc x hx).mono Ioo_subset_Icc_self).mem_closure_image h1
  have hecl : e ∈ closure γ.openTrace := hγcl 0 h0I
  have hfcl : f ∈ closure γ.openTrace := hγcl 1 h1I
  have heI : e ∈ ΩAᶜ := hEγ ▸ hEf (run_trace E h1I)
  have hfI : f ∈ ΩDᶜ := hFγ ▸ hFf (run_trace F h0I)
  have hfA : f ∈ ΩA := by
    by_contra h
    exact Set.disjoint_left.1 hdis h hfI
  have heD : e ∈ ΩD := by
    by_contra h
    exact Set.disjoint_left.1 hdis heI h
  have hoA : Disjoint γ.openTrace A.trace := hCin.mono hγ subset_union_left
  have hoD : Disjoint γ.openTrace D.trace := hCin.mono hγ subset_union_right
  have through : ∀ (T : Set Sph) (w z x : Sph), IsClosed T → Disjoint γ.openTrace T →
      w ∈ closure γ.openTrace → w ∈ connectedComponentIn Tᶜ x → z ∈ closure γ.openTrace →
      z ∉ connectedComponentIn Tᶜ x → z ∈ T := by
    intro T w z x hT hd hw hwx hz hzx
    by_contra hzT
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hw _ hT.isOpen_compl.connectedComponentIn hwx
    have hsub : γ.openTrace ⊆ connectedComponentIn Tᶜ x := by
      rw [connectedComponentIn_eq hy1]
      exact hγo.subset_connectedComponentIn hy2 fun v hv hvT => Set.disjoint_left.1 hd hv hvT
    obtain ⟨y', hy1', hy2'⟩ := mem_closure_iff.1 hz _ hT.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hzT)
    refine hzx ?_
    rw [connectedComponentIn_eq (hsub hy2'), ← connectedComponentIn_eq hy1']
    exact mem_connectedComponentIn hzT
  have heA : e ∈ A.trace := through A.trace f e pole hAc hoA hfcl hfA hecl heI
  have hfD : f ∈ D.trace := through D.trace e f (pt 0) hDc hoD hecl heD hfcl hfI
  have hef : e ≠ f := fun h => Set.disjoint_left.1 hAD heA (h ▸ hfD)
  -- the model first path
  obtain ⟨tm, htm, sm, hsm, hts, eAm, eDm, hfinm, hstm, -, -, uA, uD⟩ :=
    stubs_times mA mD hrr mvA mvD hAD
  have hAs : A.start = pt 0 := by
    have h1 : (Xm.part 0 tm).start = Xm.run 0 := (N77_4StubsSplit.part_ends Xm 0 tm).1
    rw [← eAm, lXm.zero] at h1
    exact h1
  have hDs : D.finish = pole := by
    have h1 : (Xm.part sm 1).finish = Xm.run 1 := (N77_4StubsSplit.part_ends Xm sm 1).2
    rw [← eDm, lXm.one] at h1
    exact h1
  have h0A : pt 0 ∈ A.trace := hAs ▸ run_trace A h0I
  have h1D : pole ∈ D.trace := hDs ▸ run_trace D h1I
  have h1A : pole ∉ A.trace := fun h => Set.disjoint_left.1 hAD h h1D
  have h0D : pt 0 ∉ D.trace := fun h => Set.disjoint_left.1 hAD h0A h
  have hAf0 : A.finish ≠ pt 0 := by
    intro h
    refine mAY ?_
    rw [h, ← lYm.zero]
    exact run_trace _ h0I
  have hDs1 : D.start ≠ pole := by
    intro h
    refine mDY ?_
    rw [h, ← lYm.one]
    exact run_trace _ h1I
  have inner : ∀ (X : Curve) (p : ℝ → ℂ) (ν : ℝ → ℝ), ELift expP (pt 0) pole p X.run ν →
      ∀ t ∈ I01, ∀ t' ∈ I01, t < t' → A.finish = X.run t → D.start = X.run t' →
      t ∈ Ioo (0:ℝ) 1 ∧ t' ∈ Ioo (0:ℝ) 1 := by
    intro X p ν l t ht t' ht' htt h1 h2
    have a0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 fun h => hAf0 ?_
      rw [h1, ← h, l.zero]
    have a1 : t' < 1 := by
      refine lt_of_le_of_ne ht'.2 fun h => hDs1 ?_
      rw [h2, h, l.one]
    exact ⟨⟨a0, htt.trans_le ht'.2⟩, ⟨ht.1.trans_lt htt, a1⟩⟩
  obtain ⟨htmo, hsmo⟩ := inner Xm p' νm lXm tm htm sm hsm hts hfinm hstm
  obtain ⟨σA, hσA⟩ := lXm.surj tm htmo
  obtain ⟨σD, hσD⟩ := lXm.surj sm hsmo
  -- the clocks of the two model paths
  obtain ⟨φm, hφm, hrm⟩ := clock3 (P := A) (Q := β) (R := D) hβ0.symm hβ1
  rw [← hXm] at hrm
  have m13 : (1/3 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩
  have m23 : (2/3 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩
  have m12 : (1/2 : ℝ) ∈ I01 := ⟨by norm_num, by norm_num⟩
  have em1 : φm (1/3) = tm := by
    refine uA _ (hφm.maps m13) ?_
    rw [hrm _ m13, three_l _ _ _ le_rfl, show (3:ℝ) * (1/3) = 1 by norm_num]
    rfl
  have em2 : φm (2/3) = sm := by
    refine uD _ (hφm.maps m23) ?_
    rw [hrm _ m23, three_m _ _ _ (by norm_num) le_rfl, show (3:ℝ) * (2/3) - 1 = 1 by norm_num]
    exact hβ1
  have hβA : ∀ x ∈ Ioo (0:ℝ) 1, β.run x ∉ A.trace ∧ β.run x ∉ D.trace := by
    intro x hx
    have h1 := hβ (run_open β hx)
    exact ⟨fun h => Set.disjoint_left.1 hBin h1 (Or.inl h),
      fun h => Set.disjoint_left.1 hBin h1 (Or.inr h)⟩
  have outA : ∀ u ∈ Ioc tm 1, Xm.run u ∉ A.trace := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hφm.surj (show u ∈ I01 from ⟨htm.1.trans hu.1.le, hu.2⟩)
    have hv13 : 1/3 < v := by
      by_contra h
      have := hφm.mono hv m13 (not_lt.1 h)
      rw [em1] at this
      exact absurd hu.1 (not_lt.2 this)
    rw [hrm v hv]
    rcases lt_or_ge v (2/3) with h | h
    · rw [three_m _ _ _ hv13 h.le]
      exact (hβA _ ⟨by linarith, by linarith⟩).1
    rcases eq_or_lt_of_le h with h' | h'
    · rw [three_m _ _ _ hv13 h'.ge, ← h', show (3:ℝ) * (2/3) - 1 = 1 by norm_num]
      intro hc
      rw [show β.run 1 = D.start from hβ1] at hc
      exact Set.disjoint_left.1 hAD hc (run_trace D h0I)
    · rw [three_r _ _ _ h']
      exact fun hc => Set.disjoint_left.1 hAD hc (run_trace D ⟨by linarith, by linarith [hv.2]⟩)
  have outD : ∀ u ∈ Ico 0 sm, Xm.run u ∉ D.trace := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hφm.surj (show u ∈ I01 from ⟨hu.1, hu.2.le.trans hsm.2⟩)
    have hv23 : v < 2/3 := by
      by_contra h
      have := hφm.mono m23 hv (not_lt.1 h)
      rw [em2] at this
      exact absurd hu.2 (not_lt.2 this)
    rw [hrm v hv]
    rcases le_or_gt v (1/3) with h | h
    · rw [three_l _ _ _ h]
      exact fun hc => Set.disjoint_left.1 hAD (run_trace A ⟨by linarith [hv.1], by linarith⟩) hc
    · rw [three_m _ _ _ h hv23.le]
      exact (hβA _ ⟨by linarith, by linarith⟩).2
  have hKA : A.trace = Xm.run '' Icc 0 (νm σA) := by
    rw [hσA]
    conv_lhs => rw [eAm]
    exact N15_1.trace_part Xm le_rfl htm.1 htm.2
  have hKD : D.trace = Xm.run '' Icc sm 1 := by
    conv_lhs => rw [eDm]
    exact N15_1.trace_part Xm hsm.1 hsm.2 le_rfl
  obtain ⟨wallA, EA⟩ := walls expCover lXm hKA (by rw [hσA]; exact outA)
  have hKD' : D.trace = (fun u => Xm.run (1 - u)) '' Icc 0 (1 - νm (- -σD)) := by
    rw [neg_neg, hσD, hKD]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp only [sub_sub_cancel]⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
  obtain ⟨wallD, ED⟩ := walls negCover (lXm.shift expCover 1).mirror (sA := -σD) hKD'
    (fun u hu => by
      rw [neg_neg, hσD] at hu
      exact outD _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  -- the clock of the second model path
  obtain ⟨φ, hφ, hr⟩ := clock3 (P := E) (Q := γ) (R := F) hEγ hFγ.symm
  rw [← hYm] at hr
  set u0 := φ (1/3) with hu0
  set u1 := φ (2/3) with hu1
  set uh := φ (1/2) with huh
  have hM0 : Ym.run u0 = e := by
    rw [hu0, hr _ m13, three_l _ _ _ le_rfl, show (3:ℝ) * (1/3) = 1 by norm_num]
    exact hEγ
  have hM1 : Ym.run u1 = f := by
    rw [hu1, hr _ m23, three_m _ _ _ (by norm_num) le_rfl, show (3:ℝ) * (2/3) - 1 = 1 by norm_num]
    rfl
  have inC : ∀ v ∈ Ioo (1/3 : ℝ) (2/3), Ym.run (φ v) = γ.run (3 * v - 1) ∧ Ym.run (φ v) ∈ Cin ∧
      Ym.run (φ v) ∈ ΩA ∧ Ym.run (φ v) ∈ ΩD := by
    intro v hv
    have hvI : v ∈ I01 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hx : 3 * v - 1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have e1 : Ym.run (φ v) = γ.run (3 * v - 1) := by rw [hr v hvI, three_m _ _ _ hv.1 hv.2.le]
    have h1 := run_open γ hx
    refine ⟨e1, e1 ▸ hγ h1, ?_, ?_⟩
    · rw [e1]
      by_contra h
      exact Set.disjoint_left.1 hoA h1
        (through A.trace f _ pole hAc hoA hfcl hfA (subset_closure h1) h)
    · rw [e1]
      by_contra h
      exact Set.disjoint_left.1 hoD h1
        (through D.trace e _ (pt 0) hDc hoD hecl heD (subset_closure h1) h)
  have strict : ∀ v w, v ∈ I01 → w ∈ I01 → v ≤ w → Ym.run (φ v) ≠ Ym.run (φ w) → φ v < φ w :=
    fun v w hv hw h hne => lt_of_le_of_ne (hφ.mono hv hw h) fun hc => hne (by rw [hc])
  have hmidC : uh ∈ I01 := hφ.maps m12
  have huhC : Ym.run uh ∈ Cin := (inC _ ⟨by norm_num, by norm_num⟩).2.1
  have h0h : u0 < uh := by
    refine strict _ _ m13 m12 (by norm_num) fun h => ?_
    rw [← hu0, ← huh, hM0] at h
    exact Set.disjoint_left.1 hCin (h ▸ huhC) (Or.inl heA)
  have hh1 : uh < u1 := by
    refine strict _ _ m12 m23 (by norm_num) fun h => ?_
    rw [← hu1, ← huh, hM1] at h
    exact Set.disjoint_left.1 hCin (h ▸ huhC) (Or.inr hfD)
  have hu0I : u0 ∈ I01 := hφ.maps m13
  have hu1I : u1 ∈ I01 := hφ.maps m23
  have hpreim : ∀ u ∈ I01, ∃ v ∈ I01, φ v = u := fun u hu => hφ.surj hu
  have lt_of_φ : ∀ v w, v ∈ I01 → w ∈ I01 → φ v < φ w → v < w := by
    intro v w hv hw h
    by_contra hc
    exact absurd h (not_lt.2 (hφ.mono hw hv (not_lt.1 hc)))
  have hbetween : ∀ u ∈ Ioo u0 u1, ∃ v ∈ Ioo (1/3 : ℝ) (2/3), φ v = u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hpreim u ⟨hu0I.1.trans hu.1.le, hu.2.le.trans hu1I.2⟩
    exact ⟨v, ⟨lt_of_φ _ _ m13 hv hu.1, lt_of_φ _ _ hv m23 hu.2⟩, rfl⟩
  have hpreE : ∀ u ∈ Ico 0 u0, Ym.run u ∉ ΩA := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hpreim u ⟨hu.1, hu.2.le.trans hu0I.2⟩
    have h1 := lt_of_φ _ _ hv m13 hu.2
    rw [hr v hv, three_l _ _ _ h1.le]
    exact hEf (run_trace E ⟨by linarith [hv.1], by linarith⟩)
  have hpostE : ∀ u ∈ Ioc u0 1, Ym.run u ∉ A.trace := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hpreim u ⟨hu0I.1.trans hu.1.le, hu.2⟩
    have h1 := lt_of_φ _ _ m13 hv hu.1
    rcases lt_or_ge v (2/3) with h | h
    · exact fun hc => Set.disjoint_left.1 hCin (inC v ⟨h1, h⟩).2.1 (Or.inl hc)
    rcases eq_or_lt_of_le h with h' | h'
    · rw [← h', ← hu1, hM1]
      exact fun hc => Set.disjoint_left.1 hAD hc hfD
    · rw [hr v hv, three_r _ _ _ h']
      intro hc
      exact Set.disjoint_left.1 hdis (hAf hc)
        (hFf (run_trace F ⟨by linarith, by linarith [hv.2]⟩))
  have hpreF : ∀ u ∈ Ico 0 (1 - u1), Ym.run (1 - u) ∉ ΩD := by
    intro u hu
    obtain ⟨v, hv, e1⟩ := hpreim (1 - u) ⟨by linarith [hu.2, hu1I.1], by linarith [hu.1]⟩
    have h1 := lt_of_φ _ _ m23 hv (by rw [e1, ← hu1]; linarith [hu.2])
    rw [← e1, hr v hv, three_r _ _ _ h1]
    exact hFf (run_trace F ⟨by linarith, by linarith [hv.2]⟩)
  have hpostF : ∀ u ∈ Ioc (1 - u1) 1, Ym.run (1 - u) ∉ D.trace := by
    intro u hu
    obtain ⟨v, hv, e1⟩ := hpreim (1 - u) ⟨by linarith [hu.2], by linarith [hu.1, hu1I.2]⟩
    have h1 := lt_of_φ _ _ hv m23 (by rw [e1, ← hu1]; linarith [hu.1])
    rw [← e1]
    rcases le_or_gt v (1/3) with h | h
    · rw [hr v hv, three_l _ _ _ h]
      intro hc
      have hc' : E.run (3 * v) ∈ ΩAᶜ := hEf (run_trace E ⟨by linarith [hv.1], by linarith⟩)
      exact Set.disjoint_left.1 hdis hc' (hDf hc)
    · exact fun hc => Set.disjoint_left.1 hCin (inC v ⟨h, h1⟩).2.1 (Or.inr hc)
  have hnearE : ∀ᶠ v in 𝓝[>] u0, Ym.run v ∈ ΩA ∧ Ym.run v ∈ Cin := by
    filter_upwards [Ioo_mem_nhdsGT (h0h.trans hh1)] with u hu
    obtain ⟨v, hv, rfl⟩ := hbetween u hu
    exact ⟨(inC v hv).2.2.1, (inC v hv).2.1⟩
  have hnearF : ∀ᶠ v in 𝓝[>] (1 - u1), Ym.run (1 - v) ∈ ΩD ∧ Ym.run (1 - v) ∈ Cin := by
    filter_upwards [Ioo_mem_nhdsGT (show 1 - u1 < 1 - u0 by linarith [h0h.trans hh1])] with u hu
    obtain ⟨v, hv, e1⟩ := hbetween (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [← e1]
    exact ⟨(inC v hv).2.2.2, (inC v hv).2.1⟩
  have hsecE : ∀ᶠ v in 𝓝[>] u0,
      connectedComponentIn (sBall (Ym.run u0) ε \ (A.trace ∪ D.trace)) (Ym.run v) ⊆ Cin := by
    obtain ⟨c, hc, hcs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs0
    have hc0 : (0:ℝ) < c := hc
    set η := min c 1 / 6 with hη
    have hη0 : 0 < η := by
      have : 0 < min c 1 := lt_min hc0 one_pos
      positivity
    have hηc : 3 * η < c := by
      have := min_le_left c 1
      have : 0 < min c 1 := lt_min hc0 one_pos
      rw [hη]; linarith
    have hη1 : η ≤ 1/6 := by
      have := min_le_right c 1
      rw [hη]; linarith
    have hmI : (1/3 + η : ℝ) ∈ I01 := ⟨by linarith, by linarith⟩
    have hmo : (1/3 + η : ℝ) ∈ Ioo (1/3 : ℝ) (2/3) := ⟨by linarith, by linarith⟩
    have hlt : u0 < φ (1/3 + η) := by
      refine strict _ _ m13 hmI (by linarith) fun h => ?_
      rw [← hu0, hM0] at h
      exact Set.disjoint_left.1 hCin (h ▸ (inC _ hmo).2.1) (Or.inl heA)
    have hle : φ (1/3 + η) ≤ u1 := hφ.mono hmI m23 (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
    obtain ⟨v, hv, rfl⟩ := hbetween u ⟨hu.1, hu.2.trans_le hle⟩
    have hvI : v ∈ I01 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h2 := lt_of_φ _ _ hvI hmI hu.2
    rw [hM0, (inC v hv).1]
    exact hcs ⟨by linarith [hv.1], by linarith⟩
  have hsecF : ∀ᶠ v in 𝓝[>] (1 - u1),
      connectedComponentIn (sBall (Ym.run (1 - (1 - u1))) ε \ (D.trace ∪ A.trace))
        (Ym.run (1 - v)) ⊆ Cin := by
    obtain ⟨c, hc, hcs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs1
    have hc1 : c < (1:ℝ) := hc
    set η := min (1 - c) 1 / 6 with hη
    have hmin : 0 < min (1 - c) 1 := lt_min (by linarith) one_pos
    have hη0 : 0 < η := by positivity
    have hηc : 3 * η < 1 - c := by
      have := min_le_left (1 - c) 1
      rw [hη]; linarith
    have hη1 : η ≤ 1/6 := by
      have := min_le_right (1 - c) 1
      rw [hη]; linarith
    have hmI : (2/3 - η : ℝ) ∈ I01 := ⟨by linarith, by linarith⟩
    have hmo : (2/3 - η : ℝ) ∈ Ioo (1/3 : ℝ) (2/3) := ⟨by linarith, by linarith⟩
    have hlt : φ (2/3 - η) < u1 := by
      refine strict _ _ hmI m23 (by linarith) fun h => ?_
      rw [← hu1, hM1] at h
      exact Set.disjoint_left.1 hCin (h ▸ (inC _ hmo).2.1) (Or.inr hfD)
    have hle : u0 ≤ φ (2/3 - η) := hφ.mono m13 hmI (by linarith)
    filter_upwards [Ioo_mem_nhdsGT (show 1 - u1 < 1 - φ (2/3 - η) by linarith)] with u hu
    obtain ⟨v, hv, e1⟩ := hbetween (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hvI : v ∈ I01 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h2 := lt_of_φ _ _ hmI hvI (by rw [e1]; linarith [hu.2])
    rw [sub_sub_cancel, hM1, ← e1, (inC v hv).1, union_comm]
    exact hcs ⟨by linarith, by linarith [hv.2]⟩
  -- the two ends
  obtain ⟨r1, hr1, vm, hvm, hvmx, hvmI, sideE⟩ := side expCover (K := A.trace) (D := D.trace)
    (I := Cin) (E := flanks) hAc hDc h0A h1A hAD hfl sM lYm wallA EA (u₀ := u0)
    ⟨hu0I.1, (h0h.trans hh1).trans_le hu1I.2⟩ (by rw [hM0]; exact heA) hpreE hpostE hnearE hε
    hsecE (vmax := uh) h0h
  obtain ⟨r2, hr2, wm, hwm, hwmx, hwmI, sideF⟩ := side negCover (K := D.trace) (D := A.trace)
    (I := Cin) (E := flanks) hDc hAc h1D h0D hAD.symm
    (fun q hq h => hfl q hq (by rwa [union_comm]))
    (strand_mir sM) lYm.mirror wallD ED (u₀ := 1 - u1)
    ⟨by linarith [hu1I.2], by linarith [h0h.trans hh1, hu0I.1]⟩
    (by rw [sub_sub_cancel, hM1]; exact hfD) hpreF hpostF hnearF hε hsecF (vmax := 1 - uh)
    (by linarith)
  have hvmw : vm < 1 - wm := by linarith
  have hmidsub : Ym.run '' Icc vm (1 - wm) ⊆ Cin := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hbetween u ⟨hvm.1.trans_le hu.1, by
      have := hwm.1
      linarith [hu.2]⟩
    exact (inC v hv).2.1
  have hmidcpt : IsCompact (Ym.run '' Icc vm (1 - wm)) :=
    isCompact_Icc.image_of_continuousOn ((N5_2Fin.continuousOn_run Ym).mono
      (Icc_subset_Icc (hu0I.1.trans hvm.1.le) (by linarith [hwm.1, hu1I.2])))
  obtain ⟨r3, hr3, hthick⟩ := hmidcpt.exists_thickening_subset_open hCo hmidsub
  refine ⟨min r1 (min r2 r3), lt_min hr1 (lt_min hr2 hr3), ?_⟩
  intro X Y hXA hXD hXvA hXvD hL hfd
  obtain ⟨p, q, ν, μ, s, lX, lY⟩ := hL.data
  obtain ⟨t, ht, t', ht', htt, eA, eD, hfin, hst, -, -, -, -⟩ :=
    stubs_times hXA hXD hrr hXvA hXvD hAD
  obtain ⟨hto, hto'⟩ := inner X p ν lX t ht t' ht' htt hfin hst
  obtain ⟨sA, hsA⟩ := lX.surj t hto
  obtain ⟨sD, hsD⟩ := lX.surj t' hto'
  -- the parametrisations are close
  obtain ⟨eo, heo⟩ := close_reps Y Ym (hfd.trans_le le_rfl)
  set h : ℝ → ℝ := fun v => (eo.symm (projIcc 0 1 zero_le_one v) : ℝ) with hh
  have hhc : Continuous h := continuous_subtype_val.comp (eo.symm.continuous.comp continuous_projIcc)
  have hhm : StrictMonoOn h I01 := by
    intro x hx y hy hxy
    refine eo.symm.strictMono ?_
    rw [projIcc_of_mem _ hx, projIcc_of_mem _ hy]
    exact hxy
  have hb0 : eo.symm 0 = 0 := by
    have : (⊥ : unitInterval) = 0 := rfl
    rw [← this]; exact eo.symm.map_bot
  have hb1 : eo.symm 1 = 1 := by
    have : (⊤ : unitInterval) = 1 := rfl
    rw [← this]; exact eo.symm.map_top
  have hh0 : h 0 = 0 := by
    simp only [hh, projIcc_left]
    exact congrArg Subtype.val hb0
  have hh1' : h 1 = 1 := by
    simp only [hh, projIcc_right]
    exact congrArg Subtype.val hb1
  have hhI : ∀ v, h v ∈ I01 := fun v => (eo.symm _).2
  have hclose : ∀ v ∈ I01, dist (Y.run (h v)) (Ym.run v) < min r1 (min r2 r3) := by
    intro v hv
    have h1 := heo (eo.symm ⟨v, hv⟩)
    rw [eo.apply_symm_apply] at h1
    have e1 : h v = (eo.symm ⟨v, hv⟩ : ℝ) := by simp only [hh, projIcc_of_mem _ hv]
    rw [e1, N1_2.run_eq_rep, N1_2.run_eq_rep Ym ⟨v, hv⟩]
    exact h1
  -- the entry
  obtain ⟨g, k, hgm, hgi, hga⟩ := corr expCover lX lXm s.pa sM.pa (sA := sA) (sA' := σA) (by
    have e1 : A = Curve.ofFun (fun u => X.run (ν sA * u)) := by
      conv_lhs => rw [eA]
      rw [hsA]
      exact congrArg Curve.ofFun (funext fun u => by rw [zero_add, sub_zero])
    have e2 : A = Curve.ofFun (fun u => Xm.run (νm σA * u)) := by
      conv_lhs => rw [eAm]
      rw [hσA]
      exact congrArg Curve.ofFun (funext fun u => by rw [zero_add, sub_zero])
    exact e1.symm.trans e2)
  obtain ⟨a1, ha1, ha1h, ha1e, ha1n, ha1p, ha1m⟩ := sideE (sh (-k) p) (sh (-k) q)
    (strand_sh s (-k)) Y.run μ (lY.shift expCover (-k)) g sA hgm hgi (fun x hx => by
      have e1 : step (-k) = -step k := by simp only [step]; push_cast; ring
      simp only [sh, hga x hx, e1, add_neg_cancel_right]) h hhm hhc.continuousOn hh0 hh1'
    (fun v hv => (hclose v hv).trans_le (min_le_left _ _))
  -- the exit
  have revA : ∀ (Z : Curve) (c : ℝ), c ∈ I01 → D = Z.part c 1 →
      D.rev = Curve.ofFun (fun u => Z.run (1 - (1 - c) * u)) := by
    intro Z c hc eZ
    have hF : ContinuousOn (fun s => Z.run (c + (1 - c) * s)) I01 :=
      ((N17_2Window.continuous_run Z).comp (by fun_prop)).continuousOn
    conv_lhs => rw [eZ]
    show (Curve.ofFun fun s => Z.run (c + (1 - c) * s)).rev = _
    rw [rev_ofFun hF]
    exact congrArg Curve.ofFun (funext fun u => congrArg Z.run (by ring))
  obtain ⟨g', k', hgm', hgi', hga'⟩ := corr negCover lX.mirror lXm.mirror (proper_mir s.pa)
    (proper_mir sM.pa) (sA := -sD) (sA' := -σD) (by
      have e1 := revA X t' ht' eD
      have e2 := revA Xm sm hsm eDm
      have e3 : (fun u => X.run (1 - (1 - ν (- -sD)) * u)) =
          fun u => X.run (1 - (1 - t') * u) := by rw [neg_neg, hsD]
      have e4 : (fun u => Xm.run (1 - (1 - νm (- -σD)) * u)) =
          fun u => Xm.run (1 - (1 - sm) * u) := by rw [neg_neg, hσD]
      show Curve.ofFun (fun u => X.run (1 - (1 - ν (- -sD)) * u)) =
        Curve.ofFun (fun u => Xm.run (1 - (1 - νm (- -σD)) * u))
      rw [e3, e4]
      exact e1.symm.trans e2)
  set h' : ℝ → ℝ := fun v => 1 - h (1 - v) with hh'
  have hI1 : ∀ v ∈ I01, 1 - v ∈ I01 := fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  obtain ⟨b1, hb1m, hb1h, hb1e, hb1n, hb1p, hb1b⟩ := sideF (mir (sh 1 (sh k' p))) (mir (sh k' q))
    (strand_mir (strand_sh s k')) (fun u => Y.run (1 - u)) (fun x => 1 - μ (-x))
    (lY.shift expCover k').mirror g' (-sD) hgm' hgi' (fun x hx => by
      have h1 := hga' x hx
      simp only [mir] at h1
      have h2 : p (-g' x) = p' (-x) - step k' := by linear_combination -h1
      simp only [mir, sh, h2]; ring) h'
    (fun x hx y hy hxy => by
      have := hhm (hI1 y hy) (hI1 x hx) (by linarith)
      simp only [hh']; linarith)
    (continuous_const.sub (hhc.comp (continuous_const.sub continuous_id))).continuousOn
    (by simp only [hh', sub_zero, hh1', sub_self])
    (by simp only [hh', sub_self, hh0, sub_zero])
    (fun v hv => by
      simp only [hh', sub_sub_cancel]
      exact (hclose _ (hI1 v hv)).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  -- the two times
  set v1 := 1 - b1 with hv1
  have hv1I : v1 ∈ I01 := ⟨by linarith [hb1m.2], by linarith [hb1m.1]⟩
  have ha1I : a1 ∈ I01 := ⟨ha1.1, ha1.2.le⟩
  have hYa : Y.run a1 = e := ha1e.trans hM0
  have hYv : Y.run v1 = f := by
    have : Y.run v1 = Ym.run (1 - (1 - u1)) := hb1e
    rwa [sub_sub_cancel, hM1] at this
  have hvmI' : vm ∈ I01 := ⟨hu0I.1.trans hvm.1.le, hvm.2.le⟩
  have hwmI' : 1 - wm ∈ I01 := ⟨by linarith [hwm.2], by
    have := hwm.1
    linarith [hu1I.2]⟩
  have hmono : h vm < h (1 - wm) := hhm hvmI' hwmI' hvmw
  have hbv : h (1 - wm) < v1 := by
    simp only [hh'] at hb1h
    linarith
  have hav : a1 < v1 := ha1h.trans (hmono.trans hbv)
  have hlast : sSup (Y.times e) = a1 := by
    refine IsGreatest.csSup_eq ⟨⟨ha1I, hYa⟩, fun u hu => ?_⟩
    by_contra hc
    refine ha1n u ⟨not_le.1 hc, hu.1.2⟩ ?_
    rw [hM0]; exact hu.2
  have hfirst : Y.firstTime {f} = v1 := by
    have hlow : ∀ u ∈ insert (1:ℝ) {u ∈ unitInterval | Y.run u ∈ ({f} : Set Sph)}, v1 ≤ u := by
      rintro u (rfl | ⟨hu, huf⟩)
      · exact hv1I.2
      by_contra hc
      refine hb1n (1 - u) ⟨by linarith [not_le.1 hc], by linarith [hu.1]⟩ ?_
      rw [sub_sub_cancel, sub_sub_cancel, hM1]
      exact huf
    exact le_antisymm (csInf_le ⟨v1, hlow⟩ (mem_insert_of_mem _ ⟨hv1I, hYv⟩))
      (le_csInf (insert_nonempty _ _) hlow)
  intro L T
  have hL : L = a1 := hlast
  have hT : T = v1 := hfirst
  rw [hL, hT]
  obtain ⟨pe1, pe2⟩ := N77_4StubsSplit.part_ends Y a1 v1
  have hopen : ∀ u ∈ Ioo a1 v1, Y.run u ∈ Cin ∪ flanks := by
    intro u hu
    rcases le_or_gt u (h vm) with h1 | h1
    · exact ha1m u ⟨hu.1, h1⟩
    rcases le_or_gt (h (1 - wm)) u with h2 | h2
    · have h3 := hb1b (1 - u) ⟨by linarith [hu.2], by simp only [hh']; linarith⟩
      simp only [sub_sub_cancel] at h3
      exact h3
    have h3 := intermediate_value_Icc hvmw.le (hhc.continuousOn (s := Icc vm (1 - wm)))
    obtain ⟨w, hw, rfl⟩ := h3 ⟨h1.le, h2.le⟩
    refine Or.inl (hthick (mem_thickening_iff.2 ⟨Ym.run w, mem_image_of_mem _ hw, ?_⟩))
    have hwI : w ∈ I01 := ⟨hvmI'.1.trans hw.1, hw.2.trans hwmI'.2⟩
    exact (hclose w hwI).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨pe1.trans hYa, pe2.trans hYv, ?_, ?_, ?_⟩
  · have hF : ContinuousOn (fun s => Y.run (a1 + (v1 - a1) * s)) I01 :=
      ((N17_2Window.continuous_run Y).comp (by fun_prop)).continuousOn
    obtain ⟨χ, hχ⟩ := exists_clocked hF
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hχ.surj (Ioo_subset_Icc_self hz)
    have hx0 : 0 < x := by
      refine lt_of_le_of_ne hx.1 fun h0 => ?_
      rw [← h0, hχ.toClk.zero] at hz
      exact lt_irrefl _ hz.1
    have hx1 : x < 1 := by
      refine lt_of_le_of_ne hx.2 fun h1 => ?_
      rw [h1, hχ.toClk.one] at hz
      exact lt_irrefl _ hz.2
    have e1 : (Y.part a1 v1).run (χ x) = Y.run (a1 + (v1 - a1) * x) := hχ.run x hx
    rw [e1]
    refine hopen _ ⟨lt_add_of_pos_right _ (mul_pos (by linarith) hx0), ?_⟩
    have := mul_lt_mul_of_pos_left hx1 (show 0 < v1 - a1 by linarith)
    linarith
  · rw [N15_1.trace_part Y le_rfl ha1I.1 ha1I.2]
    rintro _ ⟨u, hu, rfl⟩
    exact ha1p u hu
  · rw [N15_1.trace_part Y hv1I.1 hv1I.2 le_rfl]
    rintro _ ⟨u, hu, rfl⟩
    have h1 := hb1p (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    simp only [sub_sub_cancel] at h1
    exact h1

end IGBlueprint.Lib.N77_4StubsNear
