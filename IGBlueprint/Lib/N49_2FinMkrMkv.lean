import IGBlueprint.Lib.N49_2FinMkrTur

/-!
# Node 49.2: the strong Markov property of the branch of the root (`MarkovR`)

The argument of `N49_1FinStp`, `N49_1FinMkv`, `N49_1FinMrv` for the word of the root. `exists_stopR`: a stop of the branch is a function of the
path and a stop of its completed past. `markovR`: the third clause of 21.1 at this stop, with `rest_lawR` and `rest_pathR`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin.Rad (cw tc meas_cw meas_tc)
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.N49_1Fin (RT Cts Cu cq qs qs_ex inf' meas_inf known_right hF hFm nf nfm meas_nfm meas_hFm meas_cis sn sn_eq giv_law giv_ae ext_qs RT_hF field_hF al_mem)

variable {K : ℝ} {s : Side} {v : ℂ}

/-! ### The stop -/

/-- The driver and the mark of the root, read from the past. -/
def obR (s : Side) (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ≥0 → ℝ × ℝ := fun t => (p.1 t, p.2.1 (ix s) t)

theorem meas_obR (s : Side) : Measurable (obR s) := Measurable.of_eval fun t =>
  ((measurable_pi_apply t).comp measurable_fst).prodMk ((measurable_pi_apply t).comp ((measurable_pi_apply (ix s)).comp measurable_snd.fst))

theorem live_rc (hK : 4 < K) (α : ℝ) (s : Side) : ¬(rc α K s).killed := by rw [rc_eq]; exact live_fw hK _ _

theorem ae_life (h35 : Open35_3) (hK : narrow K) (s : Side) (hv : v ∈ H) : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (rc v.arg K s), r.life = ⊤ := by
  obtain ⟨ε, h0, hc⟩ := N35_2Fin.exists_cls (legalR h35 hK s hv)
  exact (N35_2Fin.ae_good (by linarith [hK.1]) h0 hc).mono fun r h => h.1.life

theorem exists_stopR (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) {T : HField → ℝ≥0} (hT : radialStop (JR K s) (RR K s v) (ix s) T) :
    ∃ τ : Radial → ℝ≥0, RecordStop (radial K (0 / Real.sqrt K) (rc v.arg K s)) Radial.past τ ∧ ∀ᵐ g ∂JR K s, T g = τ (RR K s v g) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hm : ∀ t, Measurable fun r : Radial => r.past t := N20_1Z.measurable_past
  have hR := measurable_RR hK0 s hv
  have key : ∀ t t' : ℝ≥0, t < t' → ∃ D, MeasurableSet D ∧ ∀ᵐ g ∂JR K s, T g ≤ t ↔ (RR K s v g).past t' ∈ obR s ⁻¹' D := fun t t' hts => by
    obtain ⟨_, ⟨D, hD, rfl⟩, h⟩ := hT.2 t t' hts
    exact ⟨D, hD, h⟩
  choose D hD hDe using fun n => key (qs n) (qs n + 1) (lt_add_of_pos_right _ one_pos)
  let E : ℕ → Set Radial := fun n => (fun r : Radial => r.past (qs n + 1)) ⁻¹' (obR s ⁻¹' D n)
  have hE : ∀ n, MeasurableSet (E n) := fun n => hm _ (meas_obR s (hD n))
  have hτ := meas_inf hE
  have hTe : ∀ᵐ g ∂JR K s, T g = inf' E (RR K s v g) := by
    filter_upwards [ae_all_iff.2 hDe] with g hg
    have e : {t | ∃ n, RR K s v g ∈ E n ∧ t = qs n} = {t | ∃ n, T g ≤ qs n ∧ t = qs n} := by
      ext t; exact exists_congr fun n => and_congr_left fun _ => (hg n).symm
    unfold inf'
    rw [e]
    refine le_antisymm ?_ ?_
    · obtain ⟨n, hn⟩ := qs_ex (lt_add_of_pos_right (T g) one_pos)
      refine le_csInf ⟨_, n, hn.1.le, rfl⟩ ?_
      rintro _ ⟨n, hn, rfl⟩; exact hn
    · refine le_of_forall_gt fun a ha => ?_
      obtain ⟨n, hn⟩ := qs_ex ha
      exact (csInf_le (OrderBot.bddBelow {t | ∃ n, T g ≤ qs n ∧ t = qs n}) ⟨n, hn.1.le, rfl⟩).trans_lt hn.2
  refine ⟨inf' E, ⟨hτ.aemeasurable, fun t => ?_⟩, hTe⟩
  refine known_right (b := 0) hK0 (legalR h35 hK s hv).1 (live_rc hK.1 _ s) (ae_life h35 hK s hv) fun t' hs => ?_
  obtain ⟨D', hD', h⟩ := key t t' hs
  refine ⟨(fun r : Radial => r.past t') ⁻¹' (obR s ⁻¹' D'), ⟨_, meas_obR s hD', rfl⟩, ?_⟩
  have hM : MeasurableSet {r : Radial | r ∈ {r | inf' E r ≤ t} ↔ r ∈ (fun r : Radial => r.past t') ⁻¹' (obR s ⁻¹' D')} := by
    have a1 : MeasurableSet {r | inf' E r ≤ t} := hτ measurableSet_Iic
    have a2 : MeasurableSet ((fun r : Radial => r.past t') ⁻¹' (obR s ⁻¹' D')) := hm t' (meas_obR s hD')
    exact a1.iff a2
  rw [← radialR_law h35 hK hv]
  refine (ae_map_iff hR.aemeasurable hM).2 ?_
  filter_upwards [h, hTe] with g h1 h2
  show inf' E (RR K s v g) ≤ t ↔ _
  rw [← h2]; exact h1

/-! ### The word in the record -/

/-- The driver, the mark of the root, the turn, and the new target. -/
def yW (z : Rec) : ℝ := z.2.2.w
def yV (s : Side) (z : Rec) : ℝ := (z.2.2.data[ix s]?).elim 0 Prod.fst
def yc (s : Side) (z : Rec) : ℝ := 2*π - yV s z
def yα (s : Side) (z : Rec) : ℝ := (yW z + yc s z) / 2
def yy (s : Side) (z : Rec) : ℂ := cis (yα s z)

theorem meas_yW : Measurable yW := RMk.measurable_cw.comp measurable_snd.snd
theorem meas_yV (s : Side) : Measurable (yV s) :=
  ((RMk.measurable_elim measurable_fst 0).comp (RMk.measurable_getElem (ix s))).comp measurable_snd.snd
theorem meas_yc (s : Side) : Measurable (yc s) := measurable_const.sub (meas_yV s)
theorem meas_yα (s : Side) : Measurable (yα s) := (meas_yW.add (meas_yc s)).div_const _
theorem meas_yy (s : Side) : Measurable (yy s) := meas_cis.comp (meas_yα s)

/-- The records with a separated cut. -/
def yS (s : Side) : Set Rec := {z | yV s z - yW z ∈ Ioo 0 (2*π)}
theorem meas_yS (s : Side) : MeasurableSet (yS s) := ((meas_yV s).sub meas_yW) measurableSet_Ioo

/-- The field of the cut, from the record and the rest. -/
def U1 (K : ℝ) (s : Side) (p : Rec × DiskPair) : HField := hFm K (nfm K (p.2.2, yc s p.1), yy s p.1)

theorem meas_U1 (K : ℝ) (s : Side) : Measurable (U1 K s) :=
  (meas_hFm K).comp (((meas_nfm K).comp (measurable_snd.snd.prodMk ((meas_yc s).comp measurable_fst))).prodMk ((meas_yy s).comp measurable_fst))

/-- The path of the new target. -/
def U2 (K : ℝ) (s : Side) (p : Rec × DiskPair) : Radial :=
  IGBlueprint.jointDisk K 0 ((tc K (yα s p.1), cw (yα s p.1) K), nfm K (p.2.2, yc s p.1))

theorem meas_U2 (hK : 0 < K) (s : Side) : Measurable (U2 K s) := by
  have h0 : Measurable (IGBlueprint.jointDisk K 0) := (jointDisk_spec (K := K) (b := 0) hK).1
  have h1 : Measurable fun p : Rec × DiskPair => yα s p.1 := (meas_yα s).comp measurable_fst
  have h2 : Measurable fun p : Rec × DiskPair => nfm K (p.2.2, yc s p.1) :=
    (meas_nfm K).comp (measurable_snd.snd.prodMk ((meas_yc s).comp measurable_fst))
  have h4 : Measurable fun p : Rec × DiskPair => tc K (yα s p.1) := (meas_tc K).comp h1
  have h5 : Measurable fun p : Rec × DiskPair => cw (yα s p.1) K := (meas_cw K).comp h1
  have h6 : Measurable fun p : Rec × DiskPair => ((tc K (yα s p.1), cw (yα s p.1) K), nfm K (p.2.2, yc s p.1)) := (h4.prodMk h5).prodMk h2
  exact h0.comp h6

/-- The new path is the turned rest. -/
def Ps (K : ℝ) (s : Side) : Set (Rec × DiskPair) := {p | U2 K s p ∈ Cset ∧ p.2.1 ∈ Cset ∧
  ∀ n, (U2 K s p).W (qs n) = p.2.1.W (qs n) + yc s p.1 ∧ (U2 K s p).V 1 (qs n) = p.2.1.V (ix s) (qs n) + yc s p.1}

theorem meas_Ps (hK : 0 < K) (s : Side) : MeasurableSet (Ps K s) := by
  have h1 := meas_U2 hK s
  have h2 : Measurable fun p : Rec × DiskPair => p.2.1 := measurable_snd.fst
  have h3 : Measurable fun p : Rec × DiskPair => yc s p.1 := (meas_yc s).comp measurable_fst
  have h4 : ∀ n, MeasurableSet {p : Rec × DiskPair | (U2 K s p).W (qs n) = p.2.1.W (qs n) + yc s p.1 ∧
      (U2 K s p).V 1 (qs n) = p.2.1.V (ix s) (qs n) + yc s p.1} :=
    fun n => (measurableSet_eq_fun ((N35_2Fin.measurable_W _).comp h1) (((N35_2Fin.measurable_W _).comp h2).add h3)).inter
      (measurableSet_eq_fun ((N35_2Fin.measurable_V 1 _).comp h1) (((N35_2Fin.measurable_V (ix s) _).comp h2).add h3))
  have e : Ps K s = (U2 K s ⁻¹' Cset ∩ ((fun p : Rec × DiskPair => p.2.1) ⁻¹' Cset ∩ ⋂ n, {p : Rec × DiskPair |
      (U2 K s p).W (qs n) = p.2.1.W (qs n) + yc s p.1 ∧ (U2 K s p).V 1 (qs n) = p.2.1.V (ix s) (qs n) + yc s p.1})) := by
    ext p; simp only [Ps, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  exact (h1 measurableSet_Cset).inter ((h2 measurableSet_Cset).inter (MeasurableSet.iInter h4))

/-! ### The kernel at a record -/

/-- The records which occur. -/
def yO (K : ℝ) (s : Side) : Set Rec := {z | z.2.2.ordered ∧ ∃ w p, z.2.2 = fw s K w p}

theorem yV_eq {z : Rec} {w : ℝ} {p : ℕ → ℝ} (e : z.2.2 = fw s K w p) : yV s z = p (ix s) := by
  unfold yV; rw [e]; cases s <;> rfl

theorem yW_eq {z : Rec} {w : ℝ} {p : ℕ → ℝ} (e : z.2.2 = fw s K w p) : yW z = w := by unfold yW; rw [e]; rfl

theorem ker_lawR (h35 : Open35_3) (hK : 4 < K) {z : Rec} (hz : z ∈ yO K s) (hs : z ∈ yS s) :
    (diskK K 0 (cq K) z.2.2).map (fun x => U1 K s (z, x)) = J K := by
  obtain ⟨ho, w, p, e⟩ := hz
  have e1 := yW_eq e
  have e2 := yV_eq e
  have hs : yV s z - yW z ∈ Ioo 0 (2*π) := hs
  rw [e1, e2] at hs
  obtain ⟨hy, ha⟩ := N36_2Fin.Rad.cis_half (al_mem hs)
  rw [e] at ho ⊢
  have h := rest_lawR h35 hK ho hs hy ha
  have e3 : (fun x : DiskPair => U1 K s (z, x)) = fun x => hF K (cis ((w + (2*π - p (ix s))) / 2)) (nf K (2*π - p (ix s)) x.2) := by
    funext x
    show hF K (sn (cis ((yW z + (2*π - yV s z)) / 2))) (nf K (2*π - yV s z) x.2) = _
    rw [e1, e2, sn_eq hy]
  rw [e3]; exact h

theorem ker_pathR (hK : 4 < K) {z : Rec} (hz : z ∈ yO K s) (hs : z ∈ yS s) : ∀ᵐ x ∂diskK K 0 (cq K) z.2.2, (z, x) ∈ Ps K s := by
  obtain ⟨ho, w, p, e⟩ := hz
  have e1 := yW_eq e
  have e2 := yV_eq e
  have hs : yV s z - yW z ∈ Ioo 0 (2*π) := hs
  rw [e1, e2] at hs
  rw [e] at ho ⊢
  filter_upwards [rest_pathR hK ho hs] with x hx
  have e3 : U2 K s (z, x) = IGBlueprint.jointDisk K 0 ((tc K ((w + (2*π - p (ix s))) / 2), cw ((w + (2*π - p (ix s))) / 2) K),
      nf K (2*π - p (ix s)) x.2) := by
    show IGBlueprint.jointDisk K 0 ((tc K ((yW z + (2*π - yV s z)) / 2), cw ((yW z + (2*π - yV s z)) / 2) K), nf K (2*π - yV s z) x.2) = _
    rw [e1, e2]
  have e4 : yc s z = 2*π - p (ix s) := by unfold yc; rw [e2]
  refine ⟨e3 ▸ hx.1, hx.2.1, fun n => ?_⟩
  show (U2 K s (z, x)).W _ = x.1.W _ + yc s z ∧ (U2 K s (z, x)).V 1 _ = x.1.V (ix s) _ + yc s z
  rw [e3, e4]; exact hx.2.2 (qs n)

/-! ### The strong Markov property -/

/-- The record of the branch at the stop, and the rest with its field. -/
def FR (K : ℝ) (s : Side) (v : ℂ) (τ : Radial → ℝ≥0) (g : HField) : Rec := (RR K s v g).record (rc v.arg K s) (τ (RR K s v g))
def GR (K : ℝ) (s : Side) (v : ℂ) (τ : Radial → ℝ≥0) (g : HField) : DiskPair :=
  ((RR K s v g).rest (τ (RR K s v g)), (RR K s v g).rechart 0 (chi K) 0 (τ (RR K s v g)) (diskTargetField K v g))

theorem given_branchR (h35 : Open35_3) (hK : narrow K) (hv : v ∈ H) {τ : Radial → ℝ≥0}
    (hτ : RecordStop (radial K (0 / Real.sqrt K) (rc v.arg K s)) Radial.past τ) :
    Given (JR K s) (FR K s v τ) (GR K s v τ) fun z => diskK K 0 (cq K) z.2.2 := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨M, hM⟩ := N35_2Fin.exists_data (N35_2Fin.diskK_spec K 0 (cq K) hK0) (legalR h35 hK s hv).1 (ae_life h35 hK s hv)
  have h := hM.given τ hτ
  have hst : (rc v.arg K s).strength K = 0 := circR hK s v ▸ (open_R h35 hK s hv).2.2.1
  rw [hst] at h
  have hm : Measurable fun g => (RR K s v g, diskTargetField K v g) :=
    (measurable_RR hK0 s hv).prodMk (N33_1Fin.measurable_diskTargetField K hv)
  have e : diskK K 0 (cq K) (rc v.arg K s) = (JR K s).map fun g => (RR K s v g, diskTargetField K v g) := by
    rw [← rk_eq hK s hv]; exact (pairR_law h35 hK s hv).2.symm
  rw [e] at h
  exact N27_1Fin.given_pull hm h

/-- **The step `MarkovR`.** -/
theorem markovR (h35 : Open35_3) : MarkovR := fun K s hK v hv T hT => by
  have h4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hprob : IsProbabilityMeasure (JR K s) := N15_8Fin.isProb_field K _
  have hprobJ : IsProbabilityMeasure (J K) := N15_8Fin.isProb_field K .bare
  obtain ⟨τ, hτ, hTe⟩ := exists_stopR h35 hK hv hT
  have hg := given_branchR h35 hK hv hτ
  have hFa := hg.1
  set F' := hFa.mk (FR K s v τ)
  have hF' : Measurable F' := hFa.measurable_mk
  have hFe : FR K s v τ =ᵐ[JR K s] F' := hFa.ae_eq_mk
  have hg' := N27_1Fin.given_congr hg hFe
  obtain ⟨ε, h0, hgood⟩ := goodR_ae (s := s) h35 hK hv
  have hfine := fineRStep h35 K s hK v hv
  -- the record at a path
  have hO : ∀ᵐ g ∂JR K s, F' g ∈ yO K s := by
    filter_upwards [hFe, hgood] with g h1 h2
    rw [← h1]
    exact ⟨(h2.1.cut _).ord, _, _, atCut_rc _ _ _⟩
  have hread : ∀ᵐ g ∂JR K s, yW (F' g) = (cr K s v g (T g)).W ∧ yV s (F' g) = (cr K s v g (T g)).V ∧ (F' g).1 = T g ∧
      obR s (F' g).2.1 = oneMark (RR K s v g) (ix s) (T g) := by
    filter_upwards [hFe, hTe] with g h1 h2
    rw [← h1, h2]; refine ⟨rfl, ?_, rfl, rfl⟩
    exact yV_eq (K := K) (s := s) (z := FR K s v τ g) (w := (RR K s v g).W (τ (RR K s v g)))
      (p := fun i => (RR K s v g).V i (τ (RR K s v g))) rfl
  set Sep : Set HField := {g | (cr K s v g (T g)).separated}
  have hsep : ∀ᵐ g ∂JR K s, g ∈ Sep ↔ F' g ∈ yS s := by
    filter_upwards [hread] with g h1
    show (cr K s v g (T g)).V - (cr K s v g (T g)).W ∈ Ioo 0 (2*π) ↔ yV s (F' g) - yW (F' g) ∈ Ioo 0 (2*π)
    rw [h1.1, h1.2.1]
  have hSn : NullMeasurableSet Sep (JR K s) := ⟨F' ⁻¹' yS s, hF' (meas_yS s), hsep.mono fun g h => propext h⟩
  -- the field of the cut
  have hy : ∀ᵐ g ∂JR K s, g ∈ Sep → (cr K s v g (T g)).v ∈ H ∧ (cr K s v g (T g)).v = yy s (F' g) ∧
      (cr K s v g (T g)).v.arg = yα s (F' g) ∧ (cr K s v g (T g)).field K g = U1 K s (F' g, GR K s v τ g) := by
    filter_upwards [hread, hfine, hTe] with g h1 h2 h3 hs
    have hc : Cu (cr K s v g (T g)) := h2.cu hv hs
    have e1 : (fullTurn - (cr K s v g (T g)).gap) / 2 = yα s (F' g) := by
      unfold yα yc; rw [h1.1, h1.2.1]
      show (2*π - ((cr K s v g (T g)).V - (cr K s v g (T g)).W)) / 2 = _
      ring
    have e2 : (cr K s v g (T g)).v = yy s (F' g) := by unfold yy; rw [← e1]; rfl
    have hm : yα s (F' g) ∈ Ioo 0 π := by
      have h5 : (cr K s v g (T g)).gap ∈ Ioo 0 fullTurn := hs
      rw [← e1]; unfold fullTurn at h5 ⊢; constructor <;> linarith [h5.1, h5.2]
    refine ⟨hc.v_mem, e2, by rw [e2]; exact (N36_2Fin.Rad.cis_half hm).2, ?_⟩
    rw [field_hF hc K g]
    show hF K (cr K s v g (T g)).v (nf K (2*π - (cr K s v g (T g)).V) ((RR K s v g).rechart 0 (chi K) 0 (T g) (diskTargetField K v g))) =
      hF K (sn (yy s (F' g))) (nf K (2*π - yV s (F' g)) ((RR K s v g).rechart 0 (chi K) 0 (τ (RR K s v g)) (diskTargetField K v g)))
    rw [← e2, sn_eq hc.v_mem, h1.2.1, h3]
  have hker : ∀ᵐ g ∂JR K s, F' g ∈ yS s → (diskK K 0 (cq K) (F' g).2.2).map (fun x => U1 K s (F' g, x)) = J K :=
    hO.mono fun g h1 h2 => ker_lawR h35 h4 h1 h2
  have hU1a : AEMeasurable (fun g => U1 K s (F' g, GR K s v τ g)) (JR K s) := (meas_U1 K s).comp_aemeasurable (hF'.aemeasurable.prodMk hg.2.1)
  have hrs : ∀ {p : HField → Prop}, (∀ᵐ g ∂JR K s, g ∈ Sep → p g) → ∀ᵐ g ∂(JR K s).restrict Sep, p g := fun h => (ae_restrict_iff'₀ hSn).2 h
  have hfe : (fun g => U1 K s (F' g, GR K s v τ g)) =ᵐ[(JR K s).restrict Sep] fun g => (cr K s v g (T g)).field K g :=
    hrs (hy.mono fun g h1 h2 => (h1 h2).2.2.2.symm)
  let R : Rec → ℝ≥0 × (ℝ≥0 → ℝ × ℝ) := fun z => (z.1, obR s z.2.1)
  have hR : Measurable R := measurable_fst.prodMk ((meas_obR s).comp measurable_snd.fst)
  have hRe : ∀ᵐ g ∂JR K s, R (F' g) = (T g, oneMark (RR K s v g) (ix s) (T g)) := hread.mono fun g h => Prod.ext h.2.2.1 h.2.2.2
  refine ⟨⟨((hR.comp hF').aemeasurable.congr hRe).restrict, hU1a.restrict.congr hfe, aemeasurable_const, ae_of_all _ fun _ => hprobJ,
    fun A B hA hB => ?_⟩, ?_⟩
  · have hA' : MeasurableSet (R ⁻¹' A ∩ yS s) := (hR hA).inter (meas_yS s)
    have k := giv_law hg' hF' (meas_U1 K s) hker hA' inter_subset_right hB
    rw [setLIntegral_const]
    have k1 : (JR K s).restrict Sep {g | (T g, oneMark (RR K s v g) (ix s) (T g)) ∈ A ∧ (cr K s v g (T g)).field K g ∈ B} =
        JR K s {g | F' g ∈ R ⁻¹' A ∩ yS s ∧ U1 K s (F' g, GR K s v τ g) ∈ B} := by
      rw [Measure.restrict_apply₀' hSn]
      refine measure_congr ?_
      filter_upwards [hy, hsep, hRe] with g h1 h2 h3
      refine propext ?_
      show ((T g, oneMark (RR K s v g) (ix s) (T g)) ∈ A ∧ (cr K s v g (T g)).field K g ∈ B) ∧ g ∈ Sep ↔
        (R (F' g) ∈ A ∧ F' g ∈ yS s) ∧ _
      rw [h3, ← h2]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, (h1 c).2.2.2 ▸ b⟩
      · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨a, (h1 c).2.2.2.symm ▸ b⟩, c⟩
    have k2 : (JR K s).restrict Sep ((fun g => (T g, oneMark (RR K s v g) (ix s) (T g))) ⁻¹' A) = JR K s (F' ⁻¹' (R ⁻¹' A ∩ yS s)) := by
      rw [Measure.restrict_apply₀' hSn]
      refine measure_congr ?_
      filter_upwards [hsep, hRe] with g h2 h3
      refine propext ?_
      show (T g, oneMark (RR K s v g) (ix s) (T g)) ∈ A ∧ g ∈ Sep ↔ R (F' g) ∈ A ∧ F' g ∈ yS s
      rw [h3, ← h2]
    rw [k1, k2]; exact k
  · refine hrs ?_
    have hQ := giv_ae hg' hF' (meas_yS s) (meas_Ps hK0 s) (hO.mono fun g h1 h2 => ker_pathR h4 h1 h2)
    filter_upwards [hQ, hy, hsep, hread, hTe] with g h1 h2 h3 h5 h6 hs
    obtain ⟨a1, a2, a3, a4⟩ := h2 hs
    obtain ⟨q1, q2, q3⟩ := h1 (h3.1 hs)
    have e : RT K (cr K s v g (T g)).v ((cr K s v g (T g)).field K g) = U2 K s (F' g, GR K s v τ g) := by
      rw [a4]
      show RT K _ (hF K (sn (yy s (F' g))) (nfm K ((GR K s v τ g).2, yc s (F' g)))) = _
      rw [← a2, sn_eq a1, RT_hF a1, a3]; rfl
    show Cts (RT K _ _) ∧ ResR (ix s) _ (RT K _ _) _
    rw [e]
    have ec : yc s (F' g) = 2*π - (RR K s v g).V (ix s) (T g) := by unfold yc; rw [h5.2.1]; rfl
    refine ⟨q1, fun t => ?_⟩
    have b1 := ext_qs q1.1 q2.1 (fun n => (q3 n).1) t
    have b2 := ext_qs (q1.2 1) (q2.2 (ix s)) (fun n => (q3 n).2) t
    rw [ec] at b1 b2
    rw [h6] at b1 b2 ⊢
    exact ⟨b1, b2⟩

end IGBlueprint.Lib.N49_2Fin
