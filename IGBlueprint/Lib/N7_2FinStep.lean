import IGBlueprint.Lib.N7_2FinLaw
import InteractingSLE.Spec.Sec7.ContinuityProb10Seed

/-!
# Node 7.2: the continued evolution with the new weights

`exists_cont`: after the Girsanov step up to the exit time `T`, the evolution with the new weights
continues to an evolution whose stage law is that of the new word, and whose states agree with the
original ones up to `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open InteractingSLE.Sec2 (IsSLEPathUpTo)
open InteractingSLE.Sec6.Prop65
open IGBlueprint.Lib.StageLaw
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

section Path

variable {nL nR : ℕ} {xL ρL ρL' : Fin nL → ℝ} {xR ρR ρR' : Fin nR → ℝ}

/-- At a regular state the collisions with the driver only involve unchanged marks. -/
theorem goodWord_change {s : Sec2.Assembly2.MWord nL nR} (h : Sec2.Assembly2.GoodWord ρL ρR s)
    (hL : ∀ i, s.1 i = 0 → ρL i = ρL' i) (hR : ∀ i, s.2 i = 0 → ρR i = ρR' i) :
    Sec2.Assembly2.GoodWord ρL' ρR' s := by
  refine ⟨h.1, h.2.1, fun ht => h.2.2 ?_⟩
  unfold ForceWord.ThresholdCondition at ht ⊢
  have e1 : ∑ i with s.1 i = 0, ρL' i = ∑ i with s.1 i = 0, ρL i :=
    Finset.sum_congr rfl fun i hi => (hL i (Finset.mem_filter.1 hi).2).symm
  have e2 : ∑ i with s.2 i = 0, ρR' i = ∑ i with s.2 i = 0, ρR i :=
    Finset.sum_congr rfl fun i hi => (hR i (Finset.mem_filter.1 hi).2).symm
  rwa [e1, e2] at ht

end Path

/-- If `Y > 0` on the closed interval up to the capped hitting time, the hitting time is the cap. -/
theorem hitLe_eq_cap {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous fun t => Y t ω) {R : ℝ≥0}
    {ω : Ω} (h : ∀ t ≤ hitLe Y 0 R ω, 0 < Y t ω) : hitLe Y 0 R ω = R := by
  by_contra hne
  have hlt : hitLe Y 0 R ω < R := lt_of_le_of_ne (hitLe_le _ _ _ _) hne
  set T := hitLe Y 0 R ω with hT
  have hc := (hYc ω).tendsto T |>.eventually (lt_mem_nhds (h T le_rfl))
  obtain ⟨u, hu, hus⟩ : ∃ u, T < u ∧ ∀ s ∈ Icc T u, 0 < Y s ω := by
    obtain ⟨v, hv, hs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hlt).1 (mem_nhdsWithin_of_mem_nhds hc)
    obtain ⟨u, hu, huv⟩ := exists_between (mem_Ioi.1 hv)
    exact ⟨u, hu, fun s hs' => hs ⟨hs'.1, hs'.2.trans_lt huv⟩⟩
  have hle : min u R ≤ T := by
    refine le_hitLe_of_forall hYc (min_le_right _ _) fun s hs => ?_
    rcases le_total s T with h1 | h1
    · exact h s h1
    · exact hus s ⟨h1, hs.trans (min_le_left _ _)⟩
  exact absurd hle (not_le.2 (lt_min hu hlt))

/-- Two words with the same positions. -/
structure Same (u u' : Word) : Prop where
  left : u'.left.map Prod.fst = u.left.map Prod.fst
  right : u'.right.map Prod.fst = u.right.map Prod.fst

namespace Same

variable {u u' : Word}

theorem hL (h : Same u u') : u'.left.length = u.left.length := by
  simpa using congrArg List.length h.left

theorem hR (h : Same u u') : u'.right.length = u.right.length := by
  simpa using congrArg List.length h.right

theorem xL (h : Same u u') (i : Fin u'.left.length) : u'.xL i = u.xL (Fin.cast h.hL i) := by
  have e : ∀ v : Word, ∀ i : Fin v.left.length, v.xL i = (v.left.map Prod.fst)[i.1]'(by simp) :=
    fun v i => by simp [Word.xL]
  rw [e, e]
  simp only [h.left, Fin.val_cast]

theorem xR (h : Same u u') (i : Fin u'.right.length) : u'.xR i = u.xR (Fin.cast h.hR i) := by
  have e : ∀ v : Word, ∀ i : Fin v.right.length, v.xR i = (v.right.map Prod.fst)[i.1]'(by simp) :=
    fun v i => by simp [Word.xR]
  rw [e, e]
  simp only [h.right, Fin.val_cast]

/-- The weights of the second word on the marks of the first. -/
def ρL' (h : Same u u') (i : Fin u.left.length) : ℝ := u'.ρL (Fin.cast h.hL.symm i)
def ρR' (h : Same u u') (i : Fin u.right.length) : ℝ := u'.ρR (Fin.cast h.hR.symm i)

end Same

/-- The weights of a word. -/
def wts (u : Word) : Fin u.left.length ⊕ Fin u.right.length → ℝ := Sum.elim u.ρL u.ρR
/-- The positions of a word. -/
def pos (u : Word) : Fin u.left.length ⊕ Fin u.right.length → ℝ := Sum.elim u.xL u.xR
/-- The weights of the second word. -/
def Same.wts' {u u' : Word} (h : Same u u') : Fin u.left.length ⊕ Fin u.right.length → ℝ :=
  Sum.elim h.ρL' h.ρR'

section Cont

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {k : ℝ}
  {u u' : Word} {W : ℝ≥0 → Ω → ℝ} {VL : Fin u.left.length → ℝ≥0 → Ω → ℝ}
  {VR : Fin u.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- **The new evolution with its stage law.** -/
theorem exists_cont (hk : 0 < k) (E : Evo k u.xL u.ρL u.xR u.ρR P F W VL VR B) (hu : u.ordered)
    (hu' : u'.ordered) (hs : Same u u') {G : ℝ × (Fin u.left.length ⊕ Fin u.right.length → ℝ) → ℝ}
    (hG : Continuous G) (hK : IsCompact {s | 0 ≤ G s})
    (hKU : {s | 0 ≤ G s} ⊆ Reg (wts u) hs.wts') (h0 : 0 < G (0, pos u)) {n : ℝ≥0} (hn : 0 < n)
    {Q : Measure Ω}
    (hQ : Q = P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (lgM k (wts u) hs.wts' (W · ω) (Sum.elim (fun i t => VL i t ω) (fun i t => VR i t ω))
        (exitT G n W VL VR ω) - lg0 k (wts u) hs.wts' (pos u)))) :
    ∃ X : Ω → Drive, Measurable X ∧
      stLaw k u.left.length u.right.length u' =
        Q.map (fun ω => toPS u.left.length u.right.length (X ω)) ∧
      ∀ᵐ ω ∂Q, ∀ t ≤ exitT G n W VL VR ω,
        (toPS u.left.length u.right.length (X ω)).1 t = (E.S ω).1 t := by
  have hP := E.prob
  obtain ⟨hQp, B', hB', hB'c, hpath⟩ := E.girs hk hs.ρL' hs.ρR' hG hK hKU h0 hn hQ
  set T := exitT G n W VL VR with hT
  have hQP : Q ≪ P := hQ ▸ withDensity_absolutelyContinuous _ _
  have hGc : ∀ ω, Continuous fun t => G (sta W VL VR t ω) := fun ω => hG.comp (E.sta_cont ω)
  have hG0 : ∀ ω, 0 < G (sta W VL VR 0 ω) := fun ω => by rw [E.sta_zero]; exact h0
  have hT0 : ∀ ω, 0 < T ω := fun ω => by
    by_contra h
    have h' : T ω = 0 := le_antisymm (not_lt.1 h) zero_le
    have := hitLe_eq_cap hGc (R := n) (ω := ω) fun t ht => by
      have ht0 : t = 0 := le_antisymm (ht.trans h'.le) zero_le
      rw [ht0]; exact hG0 ω
    exact hn.ne' (this.symm.trans h')
  have hreg : ∀ ω, sta W VL VR (T ω) ω ∈ Reg (wts u) hs.wts' := fun ω =>
    hKU (le_of_le_hitLe hGc (hG0 ω) le_rfl)
  have hrc := E.rc
  have hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord hs.ρL' hs.ρR'
      (Sec2.Assembly2.contWord W VL VR T ω) := by
    filter_upwards [E.path] with ω hω
    refine goodWord_change (Sec7.goodWord_of_isSLEPathUpTo hω hu (hT0 ω) ENNReal.coe_lt_top)
      (fun i hi => ?_) fun i hi => ?_
    · by_contra hne
      exact (hreg ω (.inl i) hne).1 (sub_eq_zero.1 hi).symm
    · by_contra hne
      exact (hreg ω (.inr i) hne).1 (sub_eq_zero.1 hi).symm
  have hE := Sec2.Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := F) hk hB' hB'c E.Wm
    E.VLm E.VRm E.Wc E.VLc E.VRc (hQP.ae_le hpath) (E.stop hG n) hT0 (hQP.ae_le hgood)
  have hE' := StageMarkov.evol_reindex hs.hL hs.hR (xL' := u'.xL) (xR' := u'.xR) (ρL' := u'.ρL)
    (ρR' := u'.ρR) hs.xL hs.xR (fun i => by simp [Same.ρL']) (fun i => by simp [Same.ρR'])
    (fun i => rfl) (fun i => rfl) hE
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hk hE'
  have hXm := measurable_driveOf hE'.2.1 hE'.2.2.1 hE'.2.2.2.1
  refine ⟨_, hXm, stLaw_eq hk hu' hXm hEv hfrz _ _, ?_⟩
  filter_upwards [N6_1.ae_driveOf_eq hk hE'] with ω hω
  rw [toPS_eq (continuous_driveOf ω)]
  set D := driveOf u' _ _ _ _ ω with hD
  have hcl : IsClosed {t | stm u.left.length u.right.length D t = (E.S ω).1 t} :=
    isClosed_eq (continuous_stm (continuous_driveOf ω)) (E.S ω).2
  have hlt : Iio (T ω) ⊆ {t | stm u.left.length u.right.length D t = (E.S ω).1 t} := fun t ht => by
    obtain ⟨e1, e2, e3⟩ := hω t (lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ht) le_self_add)
    refine Prod.ext ?_ (funext fun i => ?_)
    · refine e1.trans ?_
      exact Sec2.concatAt_of_lt (f := (W · ω)) ht
    · rcases i with i | i
      · refine (e2 (Fin.cast hs.hL.symm i)).trans ?_
        exact Sec2.concatAt_of_lt (f := (VL i · ω)) ht
      · refine (e3 (Fin.cast hs.hR.symm i)).trans ?_
        exact Sec2.concatAt_of_lt (f := (VR i · ω)) ht
  have h := closure_minimal hlt hcl
  rw [closure_Iio' (show (Iio (T ω)).Nonempty from ⟨0, hT0 ω⟩)] at h
  exact h

end Cont

/-! ### The density on the observation fields -/

section Star

variable {k : ℝ} {u u' : Word}

/-- The density at the horizon `n`. -/
def dn (k : ℝ) {u u' : Word} (hs : Same u u') (n : ℕ)
    (f : PS (Fin u.left.length ⊕ Fin u.right.length)) : ℝ :=
  Real.exp (PS.lg k (wts u) hs.wts' (PS.hz n) f - lg0 k (wts u) hs.wts' (pos u))

theorem measurable_dn (hs : Same u u') (n : ℕ) :
    Measurable[PS.filt (Fin u.left.length ⊕ Fin u.right.length) n] (dn k hs n) :=
  Real.measurable_exp.comp (Measurable.sub_const (PS.measurable_lg k (wts u) hs.wts' le_rfl) _)

theorem star_inF (hk : 0 < k) (hu : u.legal) (hu' : u'.ordered) (hs : Same u u') {j : ℕ}
    (h0 : 0 < Ff (wts u) hs.wts' (j + 1) (0, pos u)) (n : ℕ)
    {A : Set (PS (Fin u.left.length ⊕ Fin u.right.length))} (hA : MeasurableSet[PS.filt _ n] A) :
    stLaw k u.left.length u.right.length u' (A ∩ PS.inF (wts u) hs.wts' j n) =
      ∫⁻ f in A ∩ PS.inF (wts u) hs.wts' j n, ENNReal.ofReal (dn k hs n f)
        ∂(stLaw k u.left.length u.right.length u) := by
  obtain ⟨Ω, mΩ, P, F, W, VL, VR, B, E, hlaw⟩ := exists_evo hk hu
  have hzn : 0 < PS.hz n := by unfold PS.hz; positivity
  obtain ⟨X, hXm, hX, hag⟩ := exists_cont hk E hu.1 hu' hs (continuous_Ff _ _ _)
    (isCompact_Ff _ _ (j + 1)) (Ff_sub _ _ _) h0 hzn rfl
  set T := exitT (Ff (wts u) hs.wts' (j + 1)) (PS.hz n) W VL VR with hT
  set D : Ω → ℝ := fun ω => Real.exp
      (lgM k (wts u) hs.wts' (W · ω) (Sum.elim (fun i t => VL i t ω) (fun i t => VR i t ω))
        (T ω) - lg0 k (wts u) hs.wts' (pos u)) with hD
  have hle := (PS.filt (Fin u.left.length ⊕ Fin u.right.length)).le n
  have hAF : MeasurableSet[PS.filt _ n] (A ∩ PS.inF (wts u) hs.wts' j n) :=
    hA.inter (PS.measurableSet_inF _ _ _ _)
  have hAFm := hle _ hAF
  have hGc : ∀ ω, Continuous fun t => Ff (wts u) hs.wts' (j + 1) (sta W VL VR t ω) := fun ω =>
    (continuous_Ff _ _ _).comp (E.sta_cont ω)
  -- on the event the stop is the horizon
  have hcap : ∀ ω, (∀ t ≤ T ω, 0 ≤ Ff (wts u) hs.wts' j ((E.S ω).1 t)) → T ω = PS.hz n := fun ω h =>
    hitLe_eq_cap hGc fun t ht => (h t ht).trans_lt (Ff_lt _ _ _ _)
  have hrest : ∀ f g : PS (Fin u.left.length ⊕ Fin u.right.length), (∀ t ≤ PS.hz n, f.1 t = g.1 t) →
      ∀ S, MeasurableSet[PS.filt _ n] S → (f ∈ S ↔ g ∈ S) := by
    rintro f g h S ⟨S', -, rfl⟩
    have : PS.rest n f = PS.rest n g := funext fun t => h t.1 t.2
    simp only [mem_preimage, this]
  have hTn : ∀ ω, T ω ≤ PS.hz n := fun ω => hitLe_le _ _ _ ω
  have hSm : Measurable fun ω => toPS u.left.length u.right.length (X ω) :=
    (measurable_toPS _ _).comp hXm
  rw [hX, hlaw, Measure.map_apply hSm hAFm]
  have hev : (fun ω => toPS u.left.length u.right.length (X ω)) ⁻¹'
      (A ∩ PS.inF (wts u) hs.wts' j n) =ᵐ[P.withDensity fun ω => ENNReal.ofReal (D ω)]
      E.S ⁻¹' (A ∩ PS.inF (wts u) hs.wts' j n) := by
    filter_upwards [hag] with ω hω
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have hc := hcap ω fun t ht => by rw [← hω t ht]; exact h.2 t (ht.trans (hTn ω))
      rw [hc] at hω
      exact (hrest _ _ hω _ hAF).1 h
    · have hc := hcap ω fun t ht => h.2 t (ht.trans (hTn ω))
      rw [hc] at hω
      exact (hrest _ _ hω _ hAF).2 h
  rw [measure_congr hev, withDensity_apply _ (E.measurable_S hAFm),
    setLIntegral_map hAFm (((measurable_dn hs n).mono hle le_rfl).ennreal_ofReal) E.measurable_S]
  refine setLIntegral_congr_fun (E.measurable_S hAFm) fun ω hω => ?_
  have hc := hcap ω fun t ht => hω.2 t (ht.trans (hTn ω))
  simp only [hD, hc]
  rfl

/-- **The density of the state law on the observation fields**, on regular paths. -/
theorem star (hk : 0 < k) (hu : u.legal) (hu' : u'.ordered) (hs : Same u u')
    (h0 : (0, pos u) ∈ Reg (wts u) hs.wts') (n : ℕ)
    {A : Set (PS (Fin u.left.length ⊕ Fin u.right.length))} (hA : MeasurableSet[PS.filt _ n] A) :
    stLaw k u.left.length u.right.length u' (A ∩ PS.inR (wts u) hs.wts' n) =
      ∫⁻ f in A ∩ PS.inR (wts u) hs.wts' n, ENNReal.ofReal (dn k hs n f)
        ∂(stLaw k u.left.length u.right.length u) := by
  obtain ⟨a, ha⟩ := exists_Ff h0
  have hmono : Monotone fun j => A ∩ PS.inF (wts u) hs.wts' (a + j) n := fun i j hij =>
    inter_subset_inter_right _ (PS.inF_mono _ _ n (Nat.add_le_add_left hij a))
  have hU : A ∩ PS.inR (wts u) hs.wts' n = ⋃ j, A ∩ PS.inF (wts u) hs.wts' (a + j) n := by
    rw [← inter_iUnion, ← PS.iUnion_inF]
    congr 1
    refine Subset.antisymm (iUnion_subset fun j => ?_) (iUnion_subset fun j => subset_iUnion
      (fun j => PS.inF (wts u) hs.wts' j n) (a + j))
    exact (PS.inF_mono _ _ n (Nat.le_add_left j a)).trans
      (subset_iUnion (fun j => PS.inF (wts u) hs.wts' (a + j) n) j)
  rw [hU, hmono.measure_iUnion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_congr fun j => star_inF hk hu hu' hs
    (ha.trans ((Ff_mono _ _ _) (by omega))) n hA

end Star

end IGBlueprint.Lib.N7_2Fin
