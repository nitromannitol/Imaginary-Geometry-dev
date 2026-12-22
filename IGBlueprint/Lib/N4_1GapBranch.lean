import IGBlueprint.Lib.N4_1GapLift

/-! # Node 4.1, fact 6 (g): the branches of the argument

`Pair.branch`: over the collar, the difference of the continued arguments of the derivatives of the
two uniformizations is exactly the principal argument of the derivative of the transition map. The
two sides are lifts of one function on a connected set, and both vanish at a real point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal
open QuantumZipper (fwdMap fwdHull logDerivFwd)

namespace IGBlueprint.Lib.N4_1Gap

open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Image

/-- The continued argument of the derivative of the uniformization of `a`, read in the common
coordinate. -/
def total (A : Launch) (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ :=
  A.arg z + (logDerivFwd a.toDrive.realDriver t (localCoord A.embed z)).im

/-- The points of the outer cap which are not swallowed. -/
def alivePts (N : Nest) (A : Launch) (a : Stage) (t : ℝ≥0) : Set ℂ :=
  {z | z ∈ points N.outer.inside ∧ localCoord A.embed z ∉ a.toDrive.hull t}

section One

variable {N : Nest} {A : Launch} {a : Stage} {t : ℝ≥0} (hA : A.valid N)
  (hW : Continuous a.toDrive.realDriver)
include hA

theorem alive_mem {z : ℂ} (hz : z ∈ alivePts N A a t) :
    localCoord A.embed z ∈ QuantumZipper.H \ fwdHull a.toDrive.realDriver t :=
  ⟨(embed_pt hA hz.1).2, hz.2⟩

include hW

theorem isOpen_alive : IsOpen (alivePts N A a t) := by
  have h := hA.2.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage N.outer.inside.isOpen
    (QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW t.coe_nonneg)
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨hz.1, alive_mem hA hz⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩

theorem chain_deriv {z : ℂ} (hz : z ∈ alivePts N A a t) :
    HasDerivAt (fun z => flow a t (localCoord A.embed z))
      (Complex.exp (logDerivFwd a.toDrive.realDriver t (localCoord A.embed z)) *
        deriv (localCoord A.embed) z) z := by
  have h1 := (hA.2.2.2.2.2.2.1.differentiableAt (N.outer.inside.isOpen.mem_nhds hz.1)).hasDerivAt
  have h2 := QuantumZipper.FwdHolo.hasDerivAt_fwdMap hW t.coe_nonneg (alive_mem hA hz)
  exact (h2.comp z h1).add_const _

omit hW in
theorem chain_arg {z : ℂ} (hz : z ∈ alivePts N A a t) :
    ArgOf (total A a t z) (Complex.exp (logDerivFwd a.toDrive.realDriver t (localCoord A.embed z)) *
      deriv (localCoord A.embed) z) := by
  have h := N4_5X.argOf_mul
    (N4_5X.argOf_exp (logDerivFwd a.toDrive.realDriver t (localCoord A.embed z)))
    (hA.2.2.2.2.2.2.2.1.2 z hz.1)
  rwa [add_comm] at h

theorem total_cont : ContinuousOn (total A a t) (alivePts N A a t) := by
  intro z hz
  have h1 := (hA.2.2.2.2.2.2.2.1.1.continuousAt (N.outer.inside.isOpen.mem_nhds hz.1))
  have h2 := (hA.2.2.2.2.2.2.1.differentiableAt
    (N.outer.inside.isOpen.mem_nhds hz.1)).continuousAt
  have h3 := continuousAt_logDeriv hW t.coe_nonneg (alive_mem hA hz)
  exact (h1.add (Complex.continuous_im.continuousAt.comp
    (ContinuousAt.comp (f := localCoord A.embed) h3 h2))).continuousWithinAt

theorem chain_inj : InjOn (fun z => flow a t (localCoord A.embed z)) (alivePts N A a t) := by
  intro z hz w hw h
  refine injOn_localCoord hA hz.1 hw.1 ?_
  exact QuantumZipper.FwdHolo.injOn_fwdMap hW t.coe_nonneg (alive_mem hA hz) (alive_mem hA hw)
    (add_right_cancel h)

theorem flow_im_pos {z : ℂ} (hz : z ∈ alivePts N A a t) :
    (flow a t (localCoord A.embed z)).im = (a.toDrive.centered t (localCoord A.embed z)).im ∧
    0 < (a.toDrive.centered t (localCoord A.embed z)).im :=
  ⟨by simp [flow], (QuantumZipper.RS.im_fwdMap_le_of_le hW t.coe_nonneg le_rfl
    (alive_mem hA hz)).2⟩

/-- At an unswallowed flat point the continued argument has the limit of the argument of the
launch. -/
theorem total_tendsto (hN : N.valid) (hW0 : a.toDrive.realDriver 0 = 0) {x : ℝ}
    (hx : x ∈ Ioo N.outer.l N.outer.r) (h : (A.wall x : ℂ) ∉ closure (a.toDrive.hull t)) {c : ℝ}
    (hc : Tendsto A.arg (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 c)) :
    Tendsto (total A a t) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 c) := by
  rw [nhdsWithin_outer hN hA hx] at hc
  have h1 := (InteractingSLE.Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW hW0
    t.coe_nonneg h).comp (tendsto_local hN hA hx)
  have h2 := hc.add h1
  rw [add_zero] at h2
  exact h2

end One

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} (P : Pair N A B l r K a b S s f)
include P

theorem Pair.alive_iff_pts {t : ℝ≥0} (ht : t ≤ S) : alivePts N A a t = alivePts N B b (s t) := by
  ext z
  exact and_congr_right fun hz => not_congr (P.chart.hull t ht z hz)

/-- A flat point between `l` and `0` which is not swallowed at the time `t`. -/
theorem Pair.exists_free {t : ℝ≥0} (ht : t ≤ S) : ∃ x ∈ Ioo l 0,
    (A.wall x : ℂ) ∉ closure (a.toDrive.hull t) ∧
    (flow a t (A.wall x)).re ∈ Ioo (flow a t (A.wall l)).re (flow a t (A.wall r)).re := by
  have hl0 : l < 0 := P.zero_mem.1
  have hlr : l < r := hl0.trans P.zero_mem.2
  have hlO := P.mem_outer (left_mem_Icc.2 hlr.le)
  have hrO := P.mem_outer (right_mem_Icc.2 hlr.le)
  obtain ⟨e1, e2⟩ := P.ends_exposed ht
  have hl : (A.wall l : ℂ) ∉ closure (a.toDrive.hull t) :=
    InteractingSLE.RealContact.Term.notMem_closure_fwdHull_of_alive P.wa t.coe_nonneg e1
  have hc : ContinuousAt (fun x => (A.wall x : ℂ)) l :=
    Complex.continuous_ofReal.continuousAt.comp (wall_continuous P.hN P.hA hlO)
  have hev := (hc.eventually (isClosed_closure.isOpen_compl.mem_nhds hl)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi l))
  obtain ⟨x, h1, h2⟩ := (hev.and (Ioo_mem_nhdsGT hl0)).exists
  have hxm : x ∈ Icc l r := ⟨h2.1.le, (h2.2.trans P.zero_mem.2).le⟩
  have hxe : a.toDrive.exposed (A.wall x) t :=
    (alive_iff P.wa P.wa0 t.coe_nonneg (P.wall_neg hxm h2.2).1.ne).2 h1
  refine ⟨x, h2, h1, ?_⟩
  simp only [flow_re]
  have m1 := flow_mono P.wa P.wa0 t.coe_nonneg (wall_lt P.hA hlO (P.mem_outer hxm) h2.1) e1 hxe
  have m2 := flow_mono P.wa P.wa0 t.coe_nonneg
    (wall_lt P.hA (P.mem_outer hxm) hrO (h2.2.trans P.zero_mem.2)) hxe e2
  exact ⟨by linarith, by linarith⟩

/-- **The branches agree over the collar.** -/
theorem Pair.branch {q : ℝ} (hAB : A.matchesOn N q B) {t : ℝ≥0} (ht : t ≤ S) {O : Set ℂ}
    {ε C : ℝ}
    (T : Strip (f t) (flow a t (A.wall l)).re (flow a t (A.wall r)).re O ε C)
    (himg : ∀ y ∈ O, 0 < y.im → ∃ z ∈ points N.outer.inside,
        localCoord A.embed z ∉ a.toDrive.hull t ∧ flow a t (localCoord A.embed z) = y)
    {z : ℂ} (hz : z ∈ alivePts N A a t)
    (hre : (flow a t (localCoord A.embed z)).re ∈
      Icc (flow a t (A.wall l)).re (flow a t (A.wall r)).re)
    (him : (flow a t (localCoord A.embed z)).im ≤ ε) :
    total B b (s t) z - total A a t z =
      Complex.arg (deriv (f t) (flow a t (localCoord A.embed z))) := by
  set lo := (flow a t (A.wall l)).re
  set hi := (flow a t (A.wall r)).re
  set G : ℂ → ℂ := fun z => flow a t (localCoord A.embed z) with hG
  have hΩ : IsOpen (alivePts N A a t) := isOpen_alive P.hA P.wa
  have hΩB := P.alive_iff_pts ht
  have hGd : DifferentiableOn ℂ G (alivePts N A a t) := fun w hw =>
    (chain_deriv P.hA P.wa hw).differentiableAt.differentiableWithinAt
  have hGi : InjOn G (alivePts N A a t) := chain_inj P.hA P.wa
  let Q : Set ℂ := {y | y.re ∈ Icc lo hi ∧ y.im ∈ Ioc 0 ε}
  have hQc : IsPreconnected Q := by
    have h : Q = Complex.reLm ⁻¹' Icc lo hi ∩ Complex.imLm ⁻¹' Ioc 0 ε := by ext; simp [Q]
    rw [h]
    exact (((convex_Icc lo hi).linear_preimage _).inter
      ((convex_Ioc 0 ε).linear_preimage _)).isPreconnected
  have hQO : ∀ y ∈ Q, y ∈ O := fun y hy =>
    T.mem y hy.1 (by rw [abs_of_pos hy.2.1]; exact hy.2.2)
  have hzQ : G z ∈ Q := ⟨hre, by rw [hG]; exact ((flow_im_pos P.hA P.wa hz).1 ▸
    (flow_im_pos P.hA P.wa hz).2), him⟩
  let e := QuantumZipper.CA.univalentOPH hΩ hGd hGi
  have hsub : Q ⊆ G '' alivePts N A a t := fun y hy => by
    obtain ⟨w, h1, h2, h3⟩ := himg y (hQO y hy) hy.2.1
    exact ⟨w, ⟨h1, h2⟩, h3⟩
  have hec : ContinuousOn e.symm Q := e.continuousOn_symm.mono hsub
  have hem : MapsTo e.symm Q (alivePts N A a t) := fun y hy => e.map_target (hsub hy)
  have hinv : ∀ w ∈ alivePts N A a t, e.symm (G w) = w := fun w hw => e.left_inv hw
  have hright : ∀ y ∈ Q, G (e.symm y) = y := fun y hy => e.right_inv (hsub hy)
  have hslit : ∀ y ∈ Q, deriv (f t) y ∈ Complex.slitPlane := fun y hy =>
    Complex.mem_slitPlane_iff.2 (Or.inl (T.pos y hy.1 (by rw [abs_of_pos hy.2.1]; exact hy.2.2)))
  have hdc : ContinuousOn (deriv (f t)) O := (T.diff.deriv T.isOpen).continuousOn
  let V : ℂ → ℂ := fun z =>
    Complex.exp (logDerivFwd b.toDrive.realDriver (s t) (localCoord B.embed z)) *
      deriv (localCoord B.embed) z
  -- the chain rule through the transition map
  have hchain : ∀ w ∈ alivePts N A a t, G w ∈ O → V w = deriv (f t) (G w) *
      (Complex.exp (logDerivFwd a.toDrive.realDriver t (localCoord A.embed w)) *
        deriv (localCoord A.embed) w) := by
    intro w hw hwO
    have h1 := chain_deriv P.hB P.wb (hΩB ▸ hw)
    have h2 := ((T.diff.differentiableAt (T.isOpen.mem_nhds hwO)).hasDerivAt).comp w
      (chain_deriv P.hA P.wa hw)
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [hΩ.mem_nhds hw] with v hv
    exact (P.chart.chart t ht v hv.1 hv.2).symm
  have hconst : ∀ w ∈ alivePts N A a t, G w ∈ Q →
      total B b (s t) w - (total A a t w + Complex.arg (deriv (f t) (G w))) =
        total B b (s t) z - (total A a t z + Complex.arg (deriv (f t) (G z))) := by
    intro w hw hwQ
    have hA' : ContinuousOn (fun y => total A a t (e.symm y)) Q :=
      (total_cont P.hA P.wa).comp hec hem
    have hB' : ContinuousOn (fun y => total B b (s t) (e.symm y)) Q :=
      (total_cont P.hB P.wb).comp hec fun y hy => hΩB ▸ hem hy
    have hD' : ContinuousOn (fun y => Complex.arg (deriv (f t) y)) Q := fun y hy =>
      (Complex.continuousAt_arg (hslit y hy)).comp_continuousWithinAt ((hdc.mono hQO) y hy)
    have key := lifts_sub_const (v := fun y => V (e.symm y)) hQc hB' (hA'.add hD')
      (fun y hy => ?_) hwQ hzQ
    · simpa only [Pi.add_apply, hinv w hw, hinv z hz] using key
    · have hm := hem hy
      refine ⟨chain_arg P.hB (hΩB ▸ hm), ?_⟩
      show ArgOf (total A a t (e.symm y) + Complex.arg (deriv (f t) y)) (V (e.symm y))
      rw [hchain _ hm (by rw [hright y hy]; exact hQO y hy), hright y hy, add_comm]
      exact N4_5X.argOf_mul ⟨Complex.slitPlane_ne_zero (hslit y hy),
        (Complex.norm_mul_exp_arg_mul_I _).symm⟩ (chain_arg P.hA hm)
  -- the limit at a real point
  obtain ⟨x, hx, hxK, hxI⟩ := P.exists_free ht
  have hxm : x ∈ Icc l r := ⟨hx.1.le, (hx.2.trans P.zero_mem.2).le⟩
  have hxO := P.mem_outer hxm
  have hxe : a.toDrive.exposed (A.wall x) t :=
    (alive_iff P.wa P.wa0 t.coe_nonneg (P.wall_neg hxm hx.2).1.ne).2 hxK
  have hxK' : (B.wall x : ℂ) ∉ closure (b.toDrive.hull (s t)) :=
    off_closure_transfer P.hN P.hA P.hB (fun z hz => hz.1) (P.chart.hull t ht) hxO hxK
  have hoff := eventually_off P.wa P.hN P.hA hxO hxe
  have hin : ∀ᶠ w in 𝓝[QuantumZipper.H] (x : ℂ), w ∈ alivePts N A a t := by
    have : ∀ᶠ w in 𝓝[QuantumZipper.H] (x : ℂ), w ∈ points N.outer.inside := by
      rw [← nhdsWithin_outer P.hN P.hA hxO]
      exact self_mem_nhdsWithin
    exact this.and hoff
  have hGlim : Tendsto G (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (flow a t (A.wall x))) :=
    tendsto_flow P.hN P.hA hxO hxe hoff
  have hreal := P.flow_real hxe
  have hε : 0 < ε := hzQ.2.1.trans_le him
  have hevQ : ∀ᶠ w in 𝓝[QuantumZipper.H] (x : ℂ), G w ∈ Q := by
    have h1 := ((Complex.continuous_re.tendsto _).comp hGlim).eventually (Ioo_mem_nhds hxI.1 hxI.2)
    have h2 := ((Complex.continuous_im.tendsto _).comp hGlim).eventually
      (gt_mem_nhds (show (flow a t (A.wall x)).im < ε by rw [hreal, Complex.ofReal_im]; exact hε))
    filter_upwards [h1, h2, hin] with w h1 h2 h3
    exact ⟨Ioo_subset_Icc_self h1, (flow_im_pos P.hA P.wa h3).1 ▸ (flow_im_pos P.hA P.wa h3).2,
      h2.le⟩
  obtain ⟨c, hcA, hcB⟩ := (hAB x hxO).2.1
  have lA := total_tendsto P.hA P.wa P.hN P.wa0 hxO hxK hcA
  have lB := total_tendsto P.hB P.wb P.hN P.wb0 hxO hxK' hcB
  have hyO : flow a t (A.wall x) ∈ O := by
    rw [hreal]
    exact T.mem _ (by simpa using Ioo_subset_Icc_self hxI) (by simpa using hε.le)
  have hypos : 0 < (deriv (f t) (flow a t (A.wall x))).re := by
    rw [hreal]
    exact T.pos _ (by simpa using Ioo_subset_Icc_self hxI) (by simpa using hε.le)
  have harg0 : Complex.arg (deriv (f t) (flow a t (A.wall x))) = 0 := by
    have h := T.deriv_val (hreal ▸ hyO)
    rw [← hreal] at h
    rw [h, Complex.arg_ofReal_of_nonneg hypos.le]
  have lD : Tendsto (fun w => Complex.arg (deriv (f t) (G w))) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 0) := by
    rw [← harg0]
    exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hypos))).tendsto.comp
      (hdc.continuousAt (T.isOpen.mem_nhds hyO)).tendsto).comp hGlim
  have hlim := lB.sub (lA.add lD)
  have hcst := tendsto_nhds_unique (hlim.congr' (by
    filter_upwards [hin, hevQ] with w h1 h2 using hconst w h1 h2)) tendsto_const_nhds
  rw [add_zero, sub_self] at hcst
  linarith

end IGBlueprint.Lib.N4_1Gap
