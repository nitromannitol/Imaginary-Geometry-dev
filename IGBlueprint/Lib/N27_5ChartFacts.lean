import IGBlueprint.Lib.N27_5CrossDefs
import IGBlueprint.Lib.N27_5Transfer
import IGBlueprint.Lib.N27_5ChartPlane
import IGBlueprint.Lib.N5_2P

/-! Node 27.5, chart facts. Two passages carried into one chart see the same
local data there as the two passages that carry them. Near the meeting the chart
is a homeomorphism of the plane, and pushing a chart passage by it gives a
passage which reads the same as the carrying one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint.Lib.N27_1.Q025 (argOf_mul)
open IGBlueprint.Lib.N27_1.Q025.Items.Transfer (argOf_inv)

private theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-! ### Pushing passages and flattenings by a homeomorphism of the plane -/

def pushP (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (c : ℝ) (I : Set ℝ) (A : Passage) : Passage :=
  ⟨I, fun u => G (A.pos u), fun p q => A.arg p q + T (A.pos p) (A.pos q), A.offset - c⟩

def pushF (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (f : Flattening) : Flattening :=
  ⟨G.symm.trans f.F, fun z w => f.L (G.symm z) (G.symm w) - T (G.symm z) (G.symm w)⟩

theorem pushF_apply (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (f : Flattening) (z : ℂ) :
    (pushF G T f).F (G z) = f.F z := by
  simp [pushF]

theorem pushF_angle (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (f : Flattening) (I : Set ℝ) (c : ℝ)
    (A : Passage) (p q : ℝ) :
    (pushF G T f).angle (pushP G T c I A) p q = f.angle A p q := by
  show (A.arg p q + T (A.pos p) (A.pos q)) +
    (f.L (G.symm (G (A.pos p))) (G.symm (G (A.pos q)))
      - T (G.symm (G (A.pos p))) (G.symm (G (A.pos q)))) = A.arg p q + f.L (A.pos p) (A.pos q)
  simp only [Homeomorph.symm_apply_apply]
  ring

theorem pushF_height (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (f : Flattening) (I : Set ℝ) (c : ℝ)
    (B : Passage) (e : Side) (u : ℝ) :
    (pushF G T f).height e (pushP G T c I B) u = f.height e B u := by
  show -e.sign * ((pushF G T f).F (G (B.pos u))).im = -e.sign * (f.F (B.pos u)).im
  rw [pushF_apply]

theorem pushF_straight {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T)
    {f : Flattening} {A : Passage} {s : ℝ} (hf : f.straight A s) (c : ℝ) {I : Set ℝ} :
    (pushF G T f).straight (pushP G T c I A) s := by
  obtain ⟨hL, h0, N, hN, hm, him⟩ := hf
  have hne : ∀ z w : ℂ, z ≠ w → G.symm z ≠ G.symm w := fun z w h =>
    fun e => h (G.symm.injective e)
  have hF : ∀ u, (pushF G T f).F ((pushP G T c I A).pos u) = f.F (A.pos u) := fun u =>
    pushF_apply G T f _
  refine ⟨⟨?_, fun z _ w _ h => ?_⟩, by rw [hF]; exact h0, N, hN, ?_, fun u hu => ?_⟩
  · have hmap : ContinuousOn (fun p : ℂ × ℂ => (G.symm p.1, G.symm p.2))
        {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} :=
      (((G.symm.continuous.comp continuous_fst).prodMk
        (G.symm.continuous.comp continuous_snd))).continuousOn
    have hmt : MapsTo (fun p : ℂ × ℂ => (G.symm p.1, G.symm p.2))
        {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2}
        {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} := fun p hp =>
      ⟨mem_univ _, mem_univ _, hne _ _ hp.2.2⟩
    exact (hL.1.comp hmap hmt).sub (hT.1.comp hmap hmt)
  · have h' := hne z w h
    obtain ⟨a1, a2⟩ := hL.2 _ (mem_univ (G.symm z)) _ (mem_univ (G.symm w)) h'
    obtain ⟨b1, b2⟩ := hT.2 _ (mem_univ (G.symm z)) _ (mem_univ (G.symm w)) h'
    refine ⟨?_, ?_⟩
    · have d1 : G.symm w - G.symm z ≠ 0 := sub_ne_zero.2 h'.symm
      have d2 : w - z ≠ 0 := sub_ne_zero.2 h.symm
      have e : ((pushF G T f).F w - (pushF G T f).F z) / (w - z)
          = ((f.F (G.symm w) - f.F (G.symm z)) / (G.symm w - G.symm z))
            * ((G (G.symm w) - G (G.symm z)) / (G.symm w - G.symm z))⁻¹ := by
        show (f.F (G.symm w) - f.F (G.symm z)) / (w - z) = _
        rw [G.apply_symm_apply, G.apply_symm_apply, inv_div, div_mul_div_cancel₀ d1]
      rw [e, show (pushF G T f).L z w
          = f.L (G.symm z) (G.symm w) + -T (G.symm z) (G.symm w) from sub_eq_add_neg _ _]
      exact argOf_mul a1 (argOf_inv b1)
    · show f.L (G.symm z) (G.symm w) - T (G.symm z) (G.symm w)
        = f.L (G.symm w) (G.symm z) - T (G.symm w) (G.symm z)
      rw [a2, b2]
  · simp only [hF]; exact hm
  · rw [hF]; exact him u hu

theorem pushP_liftedSecants {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T)
    {J : Set ℝ} {v : ℝ → ℂ} {a : ℝ → ℝ → ℝ} (hv : ContinuousOn v J) (hi : InjOn v J)
    (h : liftedSecants J v a) :
    liftedSecants J (fun u => G (v u)) (fun p q => a p q + T (v p) (v q)) := by
  have hne : ∀ p ∈ secantDomain J, v p.1 ≠ v p.2 := fun p hp e =>
    hp.2.2.ne (hi hp.1 hp.2.1 e)
  refine ⟨h.1.add ?_, fun p hp => ?_⟩
  · have hmap : ContinuousOn (fun p : ℝ × ℝ => (v p.1, v p.2)) (secantDomain J) :=
      (hv.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hv.comp continuousOn_snd fun p hp => hp.2.1)
    exact hT.1.comp hmap fun p hp => ⟨mem_univ _, mem_univ _, hne p hp⟩
  · have d : v p.2 - v p.1 ≠ 0 := sub_ne_zero.2 (hne p hp).symm
    have e : G (v p.2) - G (v p.1)
        = (v p.2 - v p.1) * ((G (v p.2) - G (v p.1)) / (v p.2 - v p.1)) := by
      rw [mul_div_cancel₀ _ d]
    show ArgOf _ (G (v p.2) - G (v p.1))
    rw [e]
    exact argOf_mul (h.2 p hp) (hT.2 _ (mem_univ _) _ (mem_univ _) (hne p hp)).1

theorem pushP_localArc {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T)
    {A : Passage} {s : ℝ} (hA : A.localArc s) (c : ℝ) {I : Set ℝ} (hI : I ∈ 𝓝 s) :
    (pushP G T c I A).localArc s := by
  obtain ⟨d, hd, hsub, hc, hi, hl⟩ := hA
  obtain ⟨d', hd', hsub'⟩ := Metric.mem_nhds_iff.1 hI
  set e := min d (d' / 2) with he
  have he0 : 0 < e := lt_min hd (by positivity)
  have hed : Icc (s - e) (s + e) ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (d' / 2)]) (by linarith [min_le_left d (d' / 2)])
  have heI : Icc (s - e) (s + e) ⊆ I := fun x hx => by
    refine hsub' ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h2 : e ≤ d' / 2 := min_le_right _ _
    obtain ⟨h3, h4⟩ := hx
    constructor <;> linarith
  refine ⟨e, he0, heI, G.continuous.comp_continuousOn (hc.mono hed), ?_, ?_⟩
  · exact G.injective.comp_injOn (hi.mono hed)
  · refine pushP_liftedSecants hT (hc.mono hed) (hi.mono hed) ?_
    have hm : secantDomain (Icc (s - e) (s + e)) ⊆ secantDomain (Icc (s - d) (s + d)) :=
      fun p hp => ⟨hed hp.1, hed hp.2.1, hp.2.2⟩
    exact ⟨hl.1.mono hm, fun p hp => hl.2 p (hm hp)⟩

theorem pushP_pairedAt {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T)
    {A B : Passage} {x y : ℝ} (h : A.pairedAt B x y) (c : ℝ) {I J : Set ℝ} (hI : I ∈ 𝓝 x)
    (hJ : J ∈ 𝓝 y) : (pushP G T c I A).pairedAt (pushP G T c J B) x y :=
  ⟨pushP_localArc hT h.1 c hI, pushP_localArc hT h.2.1 c hJ, congrArg G h.2.2⟩

theorem pushP_crossesAt {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T)
    {A B : Passage} {x y : ℝ} {e : Side} (h : A.crossesAt B x y e) (c : ℝ) {I J : Set ℝ}
    (hI : I ∈ 𝓝 x) (hJ : J ∈ 𝓝 y) :
    (pushP G T c I A).crossesAt (pushP G T c J B) x y e := by
  obtain ⟨hp, f, hf, hs⟩ := h
  refine ⟨pushP_pairedAt hT hp c hI hJ, pushF G T f, pushF_straight hT hf c, ?_⟩
  simpa only [Flattening.switched, Flattening.fromSide, pushF_height] using hs

theorem pushP_onSide {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T)
    {A B : Passage} {x y : ℝ} {e : Side} (h : A.onSide B x y e) (c : ℝ) {I J : Set ℝ}
    (hI : I ∈ 𝓝 x) (hJ : J ∈ 𝓝 y) :
    (pushP G T c I A).onSide (pushP G T c J B) x y e := by
  obtain ⟨hp, f, hf, hs⟩ := h
  refine ⟨pushP_pairedAt hT hp c hI hJ, pushF G T f, pushF_straight hT hf c, ?_⟩
  simpa only [pushF_height] using hs

theorem pushP_signed {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T)
    {A B : Passage} {k x y d : ℝ} {e : Side} (h : A.signed B k x y e d) (c : ℝ)
    {I J : Set ℝ} (hI : I ∈ 𝓝 x) (hJ : J ∈ 𝓝 y) :
    (pushP G T c I A).signed (pushP G T c J B) k x y e d := by
  obtain ⟨hp, f, hf, hs, m, n, hbr, hd⟩ := h
  refine ⟨pushP_pairedAt hT hp c hI hJ, pushF G T f, pushF_straight hT hf c, ?_, m, n, ?_, ?_⟩
  · simpa only [Flattening.fromSide, pushF_height] using hs
  · have e1 : ∀ u, (pushF G T f).F ((pushP G T c J B).pos u) = f.F (B.pos u) := fun u =>
      pushF_apply G T f _
    simpa only [Flattening.branches, Flattening.halfArg, pushF_angle, e1] using hbr
  · show d = (B.offset - c) - (A.offset - c) + ((n - m : ℤ) : ℝ) * period k
    rw [hd]; ring

theorem pushP_back (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (c : ℝ) (I : Set ℝ) (A : Passage) :
    pushP G.symm (fun z w => -T (G.symm z) (G.symm w)) (-c) A.I (pushP G T c I A) = A := by
  have h1 : (fun u => G.symm (G (A.pos u))) = A.pos := by
    funext u; rw [Homeomorph.symm_apply_apply]
  have h2 : (fun p q => A.arg p q + T (A.pos p) (A.pos q)
      + -T (G.symm (G (A.pos p))) (G.symm (G (A.pos q)))) = A.arg := by
    funext p q
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    ring
  have h3 : A.offset - c - -c = A.offset := by ring
  show (⟨A.I, fun u => G.symm (G (A.pos u)), fun p q => A.arg p q + T (A.pos p) (A.pos q)
      + -T (G.symm (G (A.pos p))) (G.symm (G (A.pos q))), A.offset - c - -c⟩ : Passage) = A
  rw [h1, h2, h3]

theorem pushF_back {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} (hT : PairLift univ G T) :
    PairLift univ G.symm (fun z w => -T (G.symm z) (G.symm w)) := by
  have hne : ∀ z w : ℂ, z ≠ w → G.symm z ≠ G.symm w := fun z w h e => h (G.symm.injective e)
  refine ⟨?_, fun z _ w _ h => ?_⟩
  · have hmap : ContinuousOn (fun p : ℂ × ℂ => (G.symm p.1, G.symm p.2))
        {p : ℂ × ℂ | p.1 ∈ univ ∧ p.2 ∈ univ ∧ p.1 ≠ p.2} :=
      (((G.symm.continuous.comp continuous_fst).prodMk
        (G.symm.continuous.comp continuous_snd))).continuousOn
    exact (hT.1.comp hmap fun p hp => ⟨mem_univ _, mem_univ _, hne _ _ hp.2.2⟩).neg
  · have h' := hne z w h
    obtain ⟨b1, b2⟩ := hT.2 _ (mem_univ (G.symm z)) _ (mem_univ (G.symm w)) h'
    refine ⟨?_, ?_⟩
    · have e : (G.symm w - G.symm z) / (w - z)
          = ((G (G.symm w) - G (G.symm z)) / (G.symm w - G.symm z))⁻¹ := by
        rw [G.apply_symm_apply, G.apply_symm_apply, inv_div]
      rw [e]
      exact argOf_inv b1
    · show -T (G.symm z) (G.symm w) = -T (G.symm w) (G.symm z)
      rw [b2]

/-! ### The passage pushed out of the chart reads as the carrying one -/

/-- Everything the chart gives about one side, near its parameter. -/
structure ChartSide (k : ℝ) (G : ℂ ≃ₜ ℂ) (T : ℂ → ℂ → ℝ) (a A : Passage) (s x c : ℝ)
    (W : Set ℝ) (ψ : ℝ → ℝ) : Prop where
  nhds : W ∈ 𝓝 x
  sub : W ⊆ A.I
  ord : OrdConnected W
  cont : ContinuousOn ψ W
  at_x : ψ x = s
  mono : StrictMonoOn ψ W
  maps : MapsTo ψ W a.I
  pos : ∀ u ∈ W, a.pos (ψ u) = G (A.pos u)
  arg : ∀ p ∈ W, ∀ q ∈ W, p < q →
    a.offset + chi k * a.arg (ψ p) (ψ q)
      = (A.offset - c) + chi k * (A.arg p q + T (A.pos p) (A.pos q))
  back : ∃ I ∈ 𝓝 s, I ⊆ a.I ∧ ∃ f : ℝ → ℝ, f s = x ∧ MapsTo f I W ∧ StrictMonoOn f I ∧
    ContinuousOn f I ∧ (∀ r ∈ I, G (A.pos (f r)) = a.pos r) ∧ ∀ r ∈ I, ψ (f r) = r

theorem sameRead_push {k : ℝ} {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} {a A : Passage} {s x c : ℝ}
    {W : Set ℝ} {ψ : ℝ → ℝ} (h : ChartSide k G T a A s x c W ψ) (hIa : OrdConnected a.I)
    (hac : ContinuousOn a.pos a.I) : SameRead k a (pushP G T c W A) s x := by
  obtain ⟨I, hI, hIa', f, hfs, hmt, hmono, hcont, hpos, hψ⟩ := h.back
  have hcW : ContinuousOn (fun u => G (A.pos u)) W :=
    (hac.comp h.cont h.maps).congr fun u hu => (h.pos u hu).symm
  refine ⟨hIa, hac, h.ord, hcW, I, hI, hIa', f, hfs, hmt, hmono, hcont, hpos, ?_⟩
  intro i hi j hj hij
  have h2 := h.arg _ (hmt hi) _ (hmt hj) (hmono hi hj hij)
  rw [hψ i hi, hψ j hj] at h2
  exact h2

/-- The passage with the positions of the pushed one and the arguments of the
carrying one. -/
def readP (G : ℂ ≃ₜ ℂ) (W : Set ℝ) (ψ : ℝ → ℝ) (a A : Passage) : Passage :=
  ⟨W, fun u => G (A.pos u), fun p q => a.arg (ψ p) (ψ q), a.offset⟩

theorem sameRead_read {k : ℝ} {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} {a A : Passage} {s x c : ℝ}
    {W : Set ℝ} {ψ : ℝ → ℝ} (h : ChartSide k G T a A s x c W ψ) (hIa : OrdConnected a.I)
    (hac : ContinuousOn a.pos a.I) : SameRead k a (readP G W ψ a A) s x := by
  obtain ⟨I, hI, hIa', f, hfs, hmt, hmono, hcont, hpos, hψ⟩ := h.back
  have hcW : ContinuousOn (fun u => G (A.pos u)) W :=
    (hac.comp h.cont h.maps).congr fun u hu => (h.pos u hu).symm
  refine ⟨hIa, hac, h.ord, hcW, I, hI, hIa', f, hfs, hmt, hmono, hcont, hpos, ?_⟩
  intro i hi j hj _
  show a.offset + chi k * a.arg i j = a.offset + chi k * a.arg (ψ (f i)) (ψ (f j))
  rw [hψ i hi, hψ j hj]

theorem read_localArc {k : ℝ} {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} {a A : Passage} {s x c : ℝ}
    {W : Set ℝ} {ψ : ℝ → ℝ} (h : ChartSide k G T a A s x c W ψ) (ha : a.localArc s) :
    (readP G W ψ a A).localArc x := by
  obtain ⟨d, hd, -, hac, hi, hl⟩ := ha
  have hψx : ContinuousAt ψ x := h.cont.continuousAt h.nhds
  have h1 : W ∩ ψ ⁻¹' Ioo (s - d) (s + d) ∈ 𝓝 x := by
    refine inter_mem h.nhds (hψx.preimage_mem_nhds ?_)
    rw [h.at_x]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨e, he, hsub'⟩ := Metric.mem_nhds_iff.1 h1
  have hK : Icc (x - e / 2) (x + e / 2) ⊆ W ∩ ψ ⁻¹' Ioo (s - d) (s + d) := fun u hu => by
    refine hsub' ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨h3, h4⟩ := hu
    constructor <;> linarith
  set K := Icc (x - e / 2) (x + e / 2) with hKd
  have hKW : K ⊆ W := fun u hu => (hK hu).1
  have hψK : MapsTo ψ K (Icc (s - d) (s + d)) := fun u hu => Ioo_subset_Icc_self (hK hu).2
  have hinj : InjOn ψ K := (h.mono.mono hKW).injOn
  have heq : EqOn (fun u => G (A.pos u)) (a.pos ∘ ψ) K := fun u hu => (h.pos u (hKW hu)).symm
  have hsd : MapsTo (fun p : ℝ × ℝ => (ψ p.1, ψ p.2)) (secantDomain K)
      (secantDomain (Icc (s - d) (s + d))) := fun p hp =>
    ⟨hψK hp.1, hψK hp.2.1, h.mono (hKW hp.1) (hKW hp.2.1) hp.2.2⟩
  refine ⟨e / 2, by positivity, hKW, ?_, ?_, ?_, ?_⟩
  · exact (hac.comp (h.cont.mono hKW) hψK).congr heq
  · exact (hi.comp hinj hψK).congr heq.symm
  · have hmap : ContinuousOn (fun p : ℝ × ℝ => (ψ p.1, ψ p.2)) (secantDomain K) :=
      ((h.cont.mono hKW).comp continuousOn_fst fun p hp => hp.1).prodMk
        ((h.cont.mono hKW).comp continuousOn_snd fun p hp => hp.2.1)
    exact hl.1.comp hmap hsd
  · intro p hp
    have h2 := hl.2 _ (hsd hp)
    have e1 := h.pos _ (hKW hp.1)
    have e2 := h.pos _ (hKW hp.2.1)
    dsimp only at h2
    rw [e1, e2] at h2
    exact h2

/-- The window of one side of the chart. -/
theorem exists_chartSide {k : ℝ} {C : GateChart} {G : ℂ ≃ₜ ℂ} {T : ℂ → ℂ → ℝ} {m : ℤ}
    {z0 : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hsub : ball z0 ρ ⊆ points C.cap)
    (heq : EqOn C.map G (ball z0 ρ)) (hinj : InjOn C.map (points C.cap))
    (hm : ∀ z ∈ ball z0 ρ, ∀ w ∈ ball z0 ρ, z ≠ w → T z w = C.turn z w + m * fullTurn)
    {a A : Passage} {s x : ℝ} (hac : ContinuousOn a.pos a.I) (hcar : C.carries k a s A x)
    (hal : a.localArc s) (hz : A.pos x = z0) :
    ∃ (W : Set ℝ) (ψ : ℝ → ℝ), ChartSide k G T a A s x (chi k * (m * fullTurn)) W ψ := by
  obtain ⟨-, I, hI, hIa, t, hts, hmt, hmono, hcont, hpos, harg⟩ := hcar
  obtain ⟨d, hd, hdsub, -, hi, -⟩ := hal
  have hsI : s ∈ I := mem_of_mem_nhds hI
  have haz : G z0 = a.pos s := by
    have h := (hpos s hsI).2
    rw [hts, hz] at h
    rw [← heq (mem_ball_self hρ)]; exact h
  have has : ContinuousAt a.pos s :=
    hac.continuousAt (mem_of_superset hI hIa)
  have hopen : IsOpen (G '' ball z0 ρ) := G.isOpenMap _ isOpen_ball
  have h1 : I ∩ a.pos ⁻¹' (G '' ball z0 ρ) ∩ Ioo (s - d) (s + d) ∈ 𝓝 s := by
    refine inter_mem (inter_mem hI (has.preimage_mem_nhds (hopen.mem_nhds ?_)))
      (Ioo_mem_nhds (by linarith) (by linarith))
    exact ⟨z0, mem_ball_self hρ, haz⟩
  obtain ⟨e, he, hesub⟩ := Metric.mem_nhds_iff.1 h1
  set δ := e / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set J := Icc (s - δ) (s + δ) with hJ
  have hJs : J ⊆ I ∩ a.pos ⁻¹' (G '' ball z0 ρ) ∩ Ioo (s - d) (s + d) := fun r hr => by
    refine hesub ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨h3, h4⟩ := hr
    constructor <;> linarith
  have hJI : J ⊆ I := fun r hr => (hJs hr).1.1
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hJn : J ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hball : ∀ r ∈ J, A.pos (t r) ∈ ball z0 ρ ∧ G (A.pos (t r)) = a.pos r := by
    intro r hr
    obtain ⟨z, hzb, hzr⟩ := (hJs hr).1.2
    have hp := hpos r (hJI hr)
    have : A.pos (t r) = z := by
      refine hinj hp.1 (hsub hzb) ?_
      rw [hp.2, ← hzr, heq hzb]
    exact this ▸ ⟨hzb, hzr⟩
  have hls : s - δ ∈ J := ⟨le_rfl, by linarith⟩
  have hrs : s + δ ∈ J := ⟨by linarith, le_rfl⟩
  set W := Icc (t (s - δ)) (t (s + δ)) with hW
  have htJ : t '' J = W := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨(hmono.mono hJI).monotoneOn hls hr hr.1,
        (hmono.mono hJI).monotoneOn hr hrs hr.2⟩
    · exact intermediate_value_Icc (by linarith) (hcont.mono hJI)
  set ψ := Function.invFunOn t J with hψ
  have htinj : InjOn t J := (hmono.mono hJI).injOn
  have hψt : ∀ r ∈ J, ψ (t r) = r := fun r hr => htinj.leftInvOn_invFunOn hr
  have hψW : ∀ u ∈ W, ψ u ∈ J ∧ t (ψ u) = u := by
    intro u hu
    rw [← htJ] at hu
    exact ⟨Function.invFunOn_mem hu, Function.invFunOn_eq hu⟩
  have hψc : ContinuousOn ψ W := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨t '' (J ∩ F), ?_, ?_⟩
    · exact ((isCompact_Icc.inter_right hF).image_of_continuousOn
        (hcont.mono (inter_subset_left.trans hJI))).isClosed
    · ext u
      constructor
      · rintro ⟨huF, hu⟩
        exact ⟨⟨ψ u, ⟨(hψW u hu).1, huF⟩, (hψW u hu).2⟩, hu⟩
      · rintro ⟨⟨r, hr, rfl⟩, hu⟩
        refine ⟨?_, hu⟩
        show ψ (t r) ∈ F
        rw [hψt r hr.1]; exact hr.2
  have hψm : StrictMonoOn ψ W := by
    intro u hu v hv huv
    by_contra hle
    have h := (hmono.mono hJI).monotoneOn (hψW v hv).1 (hψW u hu).1 (not_lt.1 hle)
    rw [(hψW v hv).2, (hψW u hu).2] at h
    exact absurd huv (not_lt.2 h)
  have hbu : ∀ u ∈ W, A.pos u ∈ ball z0 ρ ∧ G (A.pos u) = a.pos (ψ u) := by
    intro u hu
    have h := hball _ (hψW u hu).1
    rwa [(hψW u hu).2] at h
  have hai : InjOn a.pos J := hi.mono fun r hr => Ioo_subset_Icc_self (hJs hr).2
  have htx : t s = x := hts
  refine ⟨W, ψ, ?_, ?_, ordConnected_Icc, hψc, ?_, hψm, ?_, ?_, ?_, ?_⟩
  · have h1 : t (s - δ) < x := htx ▸ hmono (hJI hls) hsI (by linarith)
    have h2 : x < t (s + δ) := htx ▸ hmono hsI (hJI hrs) (by linarith)
    exact Icc_mem_nhds h1 h2
  · rw [← htJ]; exact image_subset_iff.2 fun r hr => hmt (hJI hr)
  · rw [← htx]; exact hψt s hsJ
  · exact fun u hu => hIa (hJI (hψW u hu).1)
  · exact fun u hu => (hbu u hu).2.symm
  · intro p hp q hq hpq
    have h := harg _ (hJI (hψW p hp).1) _ (hJI (hψW q hq).1) (hψm hp hq hpq)
    rw [(hψW p hp).2, (hψW q hq).2] at h
    have hne : A.pos p ≠ A.pos q := by
      intro e'
      have h3 : a.pos (ψ p) = a.pos (ψ q) := by
        rw [← (hbu p hp).2, ← (hbu q hq).2, e']
      exact (hψm hp hq hpq).ne (hai (hψW p hp).1 (hψW q hq).1 h3)
    rw [h, hm _ (hbu p hp).1 _ (hbu q hq).1 hne]
    ring
  · refine ⟨J, hJn, hJI.trans hIa, t, htx, fun r hr => ?_, hmono.mono hJI, hcont.mono hJI,
      fun r hr => (hball r hr).2, hψt⟩
    rw [← htJ]; exact mem_image_of_mem t hr

/-! ### The chart facts -/

theorem ofFun_push (H : ℂ ≃ₜ ℂ) {v w : ℝ → ℂ} (hv : ContinuousOn v unitInterval)
    (hw : ContinuousOn w unitInterval)
    (h : Curve.ofFun (fun τ => pt (v τ)) = Curve.ofFun (fun τ => pt (w τ))) :
    Curve.ofFun (fun τ => pt (H (v τ))) = Curve.ofFun (fun τ => pt (H (w τ))) := by
  have hg : Continuous (OnePoint.map H) := (Homeomorph.onePointCongr H).continuous
  have hv' : ContinuousOn (fun τ => pt (v τ)) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn hv
  have hw' : ContinuousOn (fun τ => pt (w τ)) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn hw
  have h' := congrArg (fun c : Curve => c.map (OnePoint.map H)) h
  rw [IGBlueprint.Lib.N5_2.map_ofFun hv' hg, IGBlueprint.Lib.N5_2.map_ofFun hw' hg] at h'
  exact h'

theorem segment_cont {v : ℝ → ℂ} {W : Set ℝ} (hW : OrdConnected W) (hv : ContinuousOn v W)
    {p u : ℝ} (hp : p ∈ W) (hu : u ∈ W) (hpu : p ≤ u) :
    ContinuousOn (fun τ => v (p + (u - p) * τ)) unitInterval := by
  refine hv.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
  intro τ hτ
  refine hW.out hp hu ⟨?_, ?_⟩
  · have := mul_nonneg (sub_nonneg.2 hpu) hτ.1
    show p ≤ p + (u - p) * τ
    linarith
  · have := mul_le_of_le_one_right (sub_nonneg.2 hpu) hτ.2
    show p + (u - p) * τ ≤ u
    linarith

theorem chartFacts {k : ℝ} (hk : flowing k) : ChartFacts k := by
  intro C O hC a b A B s t x y haI hac hbI hbc hA hB hp
  have hCg := hC
  obtain ⟨-, -, hdiff, hinj, -, hlift, -, -⟩ := hC
  have hopen : IsOpen (points C.cap) := C.cap.2
  have hA' := hA
  have hB' := hB
  obtain ⟨-, IA, hIA, -, tA, htA, -, -, -, hposA, -⟩ := hA'
  obtain ⟨-, IB, hIB, -, tB, htB, -, -, -, hposB, -⟩ := hB'
  have h1 := hposA s (mem_of_mem_nhds hIA)
  have h2 := hposB t (mem_of_mem_nhds hIB)
  rw [htA] at h1
  rw [htB] at h2
  set z0 := A.pos x with hz0
  have hzB : B.pos y = z0 :=
    hinj h2.1 h1.1 (by rw [h2.2, h1.2, hp.2.2])
  have hd : deriv C.map z0 ≠ 0 := (hlift.2 z0 h1.1).1
  have hsd : HasStrictDerivAt C.map (deriv C.map z0) z0 :=
    (hdiff.analyticAt (hopen.mem_nhds h1.1)).hasStrictDerivAt
  obtain ⟨G, T, hT, ρ, hρ, hsub, heq⟩ :=
    exists_plane_extension hsd hd (hopen.mem_nhds h1.1)
  obtain ⟨m, hm⟩ := exists_turn_shift hCg hT hsub heq
  obtain ⟨W, ψ, sA⟩ := exists_chartSide hρ hsub heq hinj hm hac hA hp.1 hz0.symm
  obtain ⟨V, φ, sB⟩ := exists_chartSide hρ hsub heq hinj hm hbc hB hp.2.1 hzB
  set c := chi k * (m * fullTurn) with hc
  have hrA : SameRead k a (pushP G T c W A) s x := sameRead_push sA haI hac
  have hrB : SameRead k b (pushP G T c V B) t y := sameRead_push sB hbI hbc
  have hAI : A.I ∈ 𝓝 x := mem_of_superset sA.nhds sA.sub
  have hBI : B.I ∈ 𝓝 y := mem_of_superset sB.nhds sB.sub
  have germs : A.pairedAt B x y → Nonempty (Germ k (pushP G T c W A) a x s) ∧
      Nonempty (Germ k (pushP G T c V B) b y t) := by
    intro h
    obtain ⟨gA⟩ := Germ.nonempty hk hrA hp.1 (pushP_localArc hT h.1 c sA.nhds)
    obtain ⟨gB⟩ := Germ.nonempty hk hrB hp.2.1 (pushP_localArc hT h.2.1 c sB.nhds)
    exact ⟨⟨gA.symm⟩, ⟨gB.symm⟩⟩
  refine ⟨fun e => ⟨fun h => ?_, fun hpair h => ?_⟩, fun e h => ?_, fun e d h => ?_,
    fun h => ?_, fun hAo hAc hBo hBc h => ?_⟩
  · obtain ⟨⟨gA⟩, ⟨gB⟩⟩ := germs h.1
    exact Germ.crossesAt gA gB hp (pushP_crossesAt hT h c sA.nhds sB.nhds)
  · obtain ⟨⟨gA⟩, ⟨gB⟩⟩ := germs hpair
    have h' := Germ.crossesAt gA.symm gB.symm (pushP_pairedAt hT hpair c sA.nhds sB.nhds) h
    have h'' := pushP_crossesAt (pushF_back hT) h' (-c) (I := A.I) (J := B.I) hAI hBI
    rwa [pushP_back G T c W A, pushP_back G T c V B] at h''
  · obtain ⟨⟨gA⟩, ⟨gB⟩⟩ := germs h.1
    exact Germ.onSide gA gB hp (pushP_onSide hT h c sA.nhds sB.nhds)
  · obtain ⟨⟨gA⟩, ⟨gB⟩⟩ := germs h.1
    exact Germ.signed gA gB hp (pushP_signed hT h c sA.nhds sB.nhds)
  all_goals
    have hrA' : SameRead k a (readP G W ψ a A) s x := sameRead_read sA haI hac
    have hrB' : SameRead k b (readP G V φ b B) t y := sameRead_read sB hbI hbc
    have lA := read_localArc sA hp.1
    have lB := read_localArc sB hp.2.1
    obtain ⟨gA⟩ := Germ.nonempty hk hrA' hp.1 lA
    obtain ⟨gB⟩ := Germ.nonempty hk hrB' hp.2.1 lB
  · refine Germ.noCommonNear gA.symm gB.symm ?_
    obtain ⟨N, hN, M, hM, hno⟩ := h
    refine ⟨N ∩ W, inter_mem hN sA.nhds, M ∩ V, inter_mem hM sB.nhds, fun p hp' q hq hs => ?_⟩
    obtain ⟨u, hu, v, hv, hpu, hqv, e⟩ := hs
    have hu' : u ∈ W := hu
    have hv' : v ∈ V := hv
    refine hno p hp'.1 q hq.1 ⟨u, sA.sub hu', v, sB.sub hv', hpu, hqv, ?_⟩
    have cA : ContinuousOn A.pos W := by
      refine (G.symm.continuous.comp_continuousOn (hac.comp sA.cont sA.maps)).congr fun r hr => ?_
      show A.pos r = G.symm (a.pos (ψ r))
      rw [sA.pos r hr, G.symm_apply_apply]
    have cB : ContinuousOn B.pos V := by
      refine (G.symm.continuous.comp_continuousOn (hbc.comp sB.cont sB.maps)).congr fun r hr => ?_
      show B.pos r = G.symm (b.pos (φ r))
      rw [sB.pos r hr, G.symm_apply_apply]
    have s1 := segment_cont sA.ord cA hp'.2 hu' hpu.le
    have s2 := segment_cont sB.ord cB hq.2 hv' hqv.le
    have e' := ofFun_push G.symm (G.continuous.comp_continuousOn s1)
      (G.continuous.comp_continuousOn s2) e
    simp only [Function.comp, G.symm_apply_apply] at e'
    exact e'
  · refine Germ.matchedOut gA.symm gB.symm ?_
    obtain ⟨u, hu, v, hv, hxu, hyv, hag, harg⟩ := h
    have hxW : x ∈ W := mem_of_mem_nhds sA.nhds
    have hyV : y ∈ V := mem_of_mem_nhds sB.nhds
    have near : ∀ {X : Passage} {r w : ℝ} {S : Set ℝ}, S ∈ 𝓝 r → X.localArc r → r < w →
        ∃ d > 0, r + d ≤ w ∧ Icc r (r + d) ⊆ S ∧ InjOn X.pos (Icc r (r + d)) := by
      intro X r w S hS hX hrw
      obtain ⟨d0, hd0, -, -, hi, -⟩ := hX
      obtain ⟨e, he, hes⟩ := Metric.mem_nhds_iff.1 hS
      have m1 : min (min d0 (e / 2)) (w - r) ≤ d0 := (min_le_left _ _).trans (min_le_left _ _)
      have m2 : min (min d0 (e / 2)) (w - r) ≤ e / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have m3 : min (min d0 (e / 2)) (w - r) ≤ w - r := min_le_right _ _
      refine ⟨min (min d0 (e / 2)) (w - r),
        lt_min (lt_min hd0 (by positivity)) (sub_pos.2 hrw), by linarith, fun z hz => ?_,
        hi.mono (Icc_subset_Icc (by linarith) (by linarith))⟩
      refine hes ?_
      rw [mem_ball, Real.dist_eq, abs_lt]
      obtain ⟨z1, z2⟩ := hz
      constructor <;> linarith
    obtain ⟨dA, hdA, hdAu, hdAW, hiA⟩ := near sA.nhds lA hxu
    obtain ⟨dB, hdB, hdBv, hdBV, hiB⟩ := near sB.nhds lB hyv
    have hiA' : InjOn A.pos (Icc x (x + dA)) := fun p hp' q hq e => hiA hp' hq (congrArg G e)
    have hiB' : InjOn B.pos (Icc y (y + dB)) := fun p hp' q hq e => hiB hp' hq (congrArg G e)
    have s1 := segment_cont hAo hAc (sA.sub hxW) hu hxu.le
    have s2 := segment_cont hBo hBc (sB.sub hyV) hv hyv.le
    set c0 := min (min 1 (dA / (u - x))) (dB / (v - y)) with hc0
    have hux : 0 < u - x := sub_pos.2 hxu
    have hvy : 0 < v - y := sub_pos.2 hyv
    have hc00 : 0 < c0 := lt_min (lt_min one_pos (div_pos hdA hux)) (div_pos hdB hvy)
    have hc01 : c0 ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have inj : ∀ {f : ℝ → ℂ} {r w d : ℝ}, r < w → c0 ≤ d / (w - r) → InjOn f (Icc r (r + d)) →
        InjOn (fun τ => pt (f (r + (w - r) * τ))) (Icc 0 c0) := by
      intro f r w d hrw hcd hf p hp' q hq e
      have hw : 0 < w - r := sub_pos.2 hrw
      have mem : ∀ z ∈ Icc (0 : ℝ) c0, r + (w - r) * z ∈ Icc r (r + d) := by
        intro z hz
        have h3 := (le_div_iff₀ hw).1 (hz.2.trans hcd)
        have h4 := mul_nonneg hw.le hz.1
        rw [mul_comm] at h3
        exact ⟨by linarith, by linarith⟩
      have h5 := hf (mem p hp') (mem q hq) (pt_injective e)
      exact mul_left_cancel₀ hw.ne' (by linarith)
    have hFi := inj hxu ((min_le_left _ _).trans (min_le_right _ _)) hiA'
    have hGi := inj hyv (min_le_right _ _) hiB'
    have e0 : Curve.ofFun (fun τ => pt (A.pos (x + (u - x) * τ)))
        = Curve.ofFun (fun τ => pt (B.pos (y + (v - y) * τ))) := hag
    obtain ⟨τ, hτ, σ, hσ, e1⟩ := IGBlueprint.Lib.N27_5.exists_initial_match
      (OnePoint.continuous_coe.comp_continuousOn s1)
      (OnePoint.continuous_coe.comp_continuousOn s2) e0 hc00 hc01 hFi hGi
    have key : ∀ {r w d z : ℝ}, r < w → c0 ≤ d / (w - r) → z ∈ Ioc 0 c0 →
        r < r + (w - r) * z ∧ r + (w - r) * z ∈ Icc r (r + d) := by
      intro r w d z hrw hcd hz
      have hw : 0 < w - r := sub_pos.2 hrw
      have h3 := (le_div_iff₀ hw).1 (hz.2.trans hcd)
      have h4 := mul_pos hw hz.1
      rw [mul_comm] at h3
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨hxu', mu'⟩ := key hxu ((min_le_left _ _).trans (min_le_right _ _)) hτ
    obtain ⟨hyv', mv'⟩ := key hyv (min_le_right _ _) hσ
    set u' := x + (u - x) * τ with hu'
    set v' := y + (v - y) * σ with hv'
    have hu'W : u' ∈ W := hdAW mu'
    have hv'V : v' ∈ V := hdBV mv'
    have hu'u : u' ≤ u := mu'.2.trans hdAu
    have hv'v : v' ≤ v := mv'.2.trans hdBv
    have ep : A.piece x u' = B.piece y v' := by
      have r1 : (fun z => pt (A.pos (x + (u - x) * (τ * z))))
          = fun z => pt (A.pos (x + (u' - x) * z)) := by
        funext z; rw [hu']; ring_nf
      have r2 : (fun z => pt (B.pos (y + (v - y) * (σ * z))))
          = fun z => pt (B.pos (y + (v' - y) * z)) := by
        funext z; rw [hv']; ring_nf
      show Curve.ofFun (fun z => pt (A.pos (x + (u' - x) * z)))
        = Curve.ofFun (fun z => pt (B.pos (y + (v' - y) * z)))
      rw [← r1, ← r2]
      exact e1
    have c1 := segment_cont hAo hAc (sA.sub hxW) (sA.sub hu'W) hxu'.le
    have c2 := segment_cont hBo hBc (sB.sub hyV) (sB.sub hv'V) hyv'.le
    refine ⟨u', hu'W, v', hv'V, hxu', hyv', ofFun_push G c1 c2 ep, fun p hp' q hq e => ?_⟩
    have e2 : A.pos p = B.pos q := G.injective e
    have h6 := harg p ⟨hp'.1, hp'.2.trans hu'u⟩ q ⟨hq.1, hq.2.trans hv'v⟩ e2
    filter_upwards [h6] with z hz
    intro _ _ m1 m2 m3 m4 l1 l2 q1 q2
    have q1' : A.pos z.1.1 = B.pos z.1.2 := G.injective q1
    have q2' : A.pos z.2.1 = B.pos z.2.2 := G.injective q2
    have h7 := hz ⟨m1.1, m1.2.trans hu'u⟩ ⟨m2.1, m2.2.trans hv'v⟩ ⟨m3.1, m3.2.trans hu'u⟩
      ⟨m4.1, m4.2.trans hv'v⟩ l1 l2 q1' q2'
    have i1 : Icc x u' ⊆ W := sA.ord.out hxW hu'W
    have i2 : Icc y v' ⊆ V := sB.ord.out hyV hv'V
    have j1 := sA.arg _ (i1 m1) _ (i1 m3) l1
    have j2 := sB.arg _ (i2 m2) _ (i2 m4) l2
    show a.offset + chi k * a.arg (ψ z.1.1) (ψ z.2.1)
      = b.offset + chi k * b.arg (φ z.1.2) (φ z.2.2)
    rw [j1, j2, q1', q2']
    linear_combination h7

end IGBlueprint.Lib.N27_5
