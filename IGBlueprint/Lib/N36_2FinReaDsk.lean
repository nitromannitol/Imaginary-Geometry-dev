import IGBlueprint.Lib.N36_2FinReaUni
import IGBlueprint.Lib.N36_2FinReaCnd
import IGBlueprint.Lib.N36_2FinReaShr
import IGBlueprint.Lib.N36_2FinWidCod
import IGBlueprint.Lib.N36_2FinAsmA

/-!
# Node 36.2, step `RealizeStep`: the chosen disk of the future which contains a point

`disk_ex`: the disk exists. `same_window`: each scaled disk is one of the chosen disks. `cell_law`: the results of 34.3 and 34.4.
`Cel`: the measurable data on the event that the point `w` is in the future.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical unitInterval

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 Open34_4)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law)
open IGBlueprint.Lib.N34_5FinPrj (points_window)
open IGBlueprint.Lib.N22_1Fin (StdAe)

section Det

variable {k : ℝ} {u w : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l : Lens}

/-- The chosen disk. -/
def dsa (k : ℝ) (z w : ℂ) (L R : Ray) : Lens := diskAt k (wls L R) .right (w - z)

/-- **The chosen disk is a scaled disk of the future.** -/
theorem disk_ex (G : Geo k q L R c) (hu : w ∈ points (c.openSide (q i) .right)) :
    Fit k (L i) (R i) (dsa k (q i) w (L i) (R i)) ∧ w ∈ points ((dsa k (q i) w (L i) (R i)).window (q i)) := by
  have h1 : ∃ l : Lens, l.atWalls k (wls (L i) (R i)) .right ∧ l.scaled ∧ w ∈ points (l.window (q i)) := by
    rcases le_or_gt k 2 with hk | hk
    · obtain ⟨⟨l, hl, hs⟩, h2⟩ := G.one hk i
      exact ⟨l, hl, hs, by rw [(h2 l hl).1]; exact hu⟩
    · obtain ⟨l, hl, hs, h2⟩ := (G.many hk i .right).2.1 _ ⟨w, hu, rfl⟩
      exact ⟨l, hl, hs, by rw [h2]; exact mem_connectedComponentIn hu⟩
  have hp : ∀ l : Lens, w ∈ points (l.window (q i)) ↔ w - q i ∈ l.physical := fun l => by
    rw [points_window]
    exact ⟨fun ⟨x, hx, he⟩ => by rw [← he]; simpa using hx, fun h => ⟨_, h, sub_add_cancel _ _⟩⟩
  obtain ⟨l, h2, h3, h4⟩ := h1
  have h5 := Classical.epsilon_spec (p := fun l : Lens => l.atWalls k (wls (L i) (R i)) .right ∧ l.scaled ∧ w - q i ∈ l.physical)
    ⟨l, h2, h3, (hp l).1 h4⟩
  exact ⟨⟨h5.1, h5.2.1⟩, (hp _).2 h5.2.2⟩

/-- **Each scaled disk is a chosen disk.** -/
theorem same_window (G : Geo k q L R c) (hl : Fit k (L i) (R i) l) (hw : w ∈ points (l.window (q i))) :
    w ∈ points (c.openSide (q i) .right) ∧ l.window (q i) = (dsa k (q i) w (L i) (R i)).window (q i) := by
  obtain ⟨x, hx, h1⟩ := G.prj_comp i hl.1
  have h2 : w ∈ points (c.openSide (q i) .right) := connectedComponentIn_subset _ _ (h1 ▸ hw)
  obtain ⟨h3, h4⟩ := disk_ex G h2
  obtain ⟨y, hy, h5⟩ := G.prj_comp i h3.1
  refine ⟨h2, TopologicalSpace.Opens.ext ?_⟩
  show points _ = points _
  rw [h1, h5]
  rw [h1] at hw
  rw [h5] at h4
  exact (connectedComponentIn_eq hw).trans (connectedComponentIn_eq h4).symm

theorem walls_codd (G : Geo k q L R c) (i : ℕ) : Codd (wls (L i) (R i)) := by
  obtain ⟨e, e', W, -, hL, hR⟩ := G.world
  obtain ⟨j, hj⟩ := hL i
  obtain ⟨j', hj'⟩ := hR i
  have h1 : ∀ n, L i n ∈ N22_1Fin.Good := fun n => by rw [hj]; exact N32_3Fin.good_seq (W.nL _ (mem_range_self i)) j n
  have h2 : ∀ n, R i n ∈ N22_1Fin.Good := fun n => by rw [hj']; exact N32_3Fin.good_seq (W.nR _ (mem_range_self i)) j' n
  exact ⟨fun n => N26_1Fin.good_addIndex (h1 n) _, fun n => N26_1Fin.good_addIndex (h2 n) _⟩

theorem disk_cont (G : Geo k q L R c) (hl : Fit k (L i) (R i) l) : ContinuousOn (l.chartAt (q i)) (closure half) :=
  (disk_data G hl.1).1.2

end Det

section Law

variable {k : ℝ} {z w : ℂ} {L R : PlaneField → Ray}

/-- **The law of the disks** at one point. -/
theorem cell_law (h3 : Open34_3) (h4 : Open34_4) (hk : flowing k) (T : Two k z L R) :
    cellLaw (plaw (sd k)) k z (wallData L R) (wallSection k L id) (ctr k) := by
  have hP := isProb_plaw (good hk)
  by_cases h : k ≤ 2
  · exact (h3 k (plaw (sd k)) z id L R hk.1 h hP T.1 T.2).2
  · exact (h4 k (plaw (sd k)) z id L R (not_le.1 h) hk.2 hP T.1 T.2).2

/-- The event that `w` is in the future. -/
def inR (k : ℝ) (z w : ℂ) : Set PlaneField := {h | w ∈ points ((ctr k h).openSide z .right)}

theorem inR_null (hk : flowing k) (T : Two k z L R) (w : ℂ) : NullMeasurableSet (inR k z w) (plaw (sd k)) := by
  obtain ⟨h1, ψ, hψ, hψe⟩ := (N32_3Fin.n32_3 k (plaw (sd k)) z id L R hk (isProb_plaw (good hk)) T.1 T.2).2.2.2.2.1 .right
  have hm : MeasurableSet {V : Window | w ∈ points V} := by
    simpa only [singleton_subset_iff] using N4_7Inv.measurableSet_compact_sub (isCompact_singleton (x := w))
  refine (h1.nullMeasurableSet_preimage (hψ hm)).congr ?_
  filter_upwards [hψe] with h hh
  refine propext ?_
  show w ∈ points (ψ (wls (L h) (R h))) ↔ w ∈ points ((ctr k h).openSide z .right)
  have : ψ (wls (L h) (R h)) = (ctr k h).openSide z .right := hh
  rw [this]

/-- The law on the event that `w` is in the future. -/
def lawR (k : ℝ) (z w : ℂ) : Measure PlaneField := (plaw (sd k)).restrict (inR k z w)

/-- The unsigned field of the chosen disk. -/
def rwa' (k : ℝ) (z w : ℂ) (L R : PlaneField → Ray) (h : PlaneField) : HField := raw k z L (dsa k z w (L h) (R h)) h

/-- **The data of the chosen disk.** -/
structure Cel (k : ℝ) (z w : ℂ) (L R : PlaneField → Ray) : Prop where
  given : Given (lawR k z w) (fun h => wls (L h) (R h)) (rwa' k z w L R) fun _ => (plainHeights (dual k)).law
  code : AEMeasurable (fun h => (dsa k z w (L h) (R h)).chartCode) (lawR k z w)

theorem cel_of (h3 : Open34_3) (h4 : Open34_4) (hk : flowing k) (T : Two k z L R) (w : ℂ) : Cel k z w L R := by
  obtain ⟨⟨h1, f, hf, h2⟩, -, h5⟩ := cell_law h3 h4 hk T w
  have hp := N34_5FinDsk.prob_plain k
  exact ⟨given_less h5 measurable_fst, (hf.comp_aemeasurable h1).congr h2⟩

/-- What holds for almost every field of the half-plane holds for the field of the chosen disk. -/
theorem Cel.ae (hk : flowing k) (C : Cel k z w L R) {Φ : HField → Prop} (h : ∀ᵐ g ∂(plainHeights (dual k)).law, Φ g) :
    ∀ᵐ x ∂lawR k z w, Φ (rwa' k z w L R x) := by
  have hP := isProb_plaw (good hk)
  have hp := N34_5FinDsk.prob_plain k
  have : IsFiniteMeasure (lawR k z w) := by unfold lawR; infer_instance
  have h1 := law_const C.given
  refine ae_of_ae_map (f := fun x => (wls (L x) (R x), rwa' k z w L R x)) (p := fun p => Φ p.2) (C.given.1.prodMk C.given.2.1) ?_
  rw [h1]
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- The mean of the plain heights is harmonic. -/
theorem plain_hrm (K : ℝ) : Harmonic (points hWin) (plainHeights K).mean := by
  have h0 := (N9_5Fin.two_ext (-lam K) (lam K)).1
  intro v hv
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h0 v hv)
  filter_upwards [hWin.isOpen.mem_nhds hv] with y hy using N34_5FinDsk.plain_mean K hy

/-- A curve in the half-plane, seen in the plane, is measurable. -/
theorem Cel.curve (C : Cel k z w L R) (hc : ∀ᵐ h ∂lawR k z w, ContinuousOn ((dsa k z w (L h) (R h)).chartAt z) (closure half))
    {f : HField → Curve} (hf : Measurable f) (ht : ∀ᵐ h ∂lawR k z w, (f (rwa' k z w L R h)).trace ⊆ closure half) :
    AEMeasurable (fun h => (f (rwa' k z w L R h)).map ((dsa k z w (L h) (R h)).chartAt z)) (lawR k z w) := by
  refine N42_1Fin.aemeasurable_mapCurve (F := fun h => (dsa k z w (L h) (R h)).chartAt z) hc (fun p hp => ?_)
    (hf.comp_aemeasurable C.given.2.1) ht
  refine ((meas_rdc z p).comp_aemeasurable C.code).congr (ae_of_all _ fun h => ?_)
  exact rdc_code _ z hp

theorem field_congr (k : ℝ) (L : PlaneField → Ray) (h : PlaneField) : fieldCongr (sd k).r h (wallSection k L id h) :=
  ⟨(L h).groundIndex, rfl⟩

end Law

/-! ### The rays of a sample -/

/-- **The code at a point of the list is a prefix of the branch.** -/
theorem code_branch {k : ℝ} (hk : flowing k) {v : ℂ} {A : Side → PlaneField → Ray} (hA : ∀ e, Smp k v (ang e) (A e)) {W : Window × Window}
    (hW : Pair univ W) (hv : v ∈ points W.1) : ∀ᵐ h ∂plaw (sd k), ∀ e, ∀ h', fieldCongr (sd k).r h h' →
      (codeO (sd k) v (ang e * (sd k).σ) W.1 W.2 (restrictField W.2 h')).Prefix (planeBranch v (A e h)) := by
  obtain ⟨F, hF⟩ := exists_version hk
  refine ae_all_iff.2 fun e => ?_
  have hn : ∀ᵐ h ∂plaw (sd k), Nice (ray F (ang e) v h) := by
    filter_upwards [N32_1Fin.worldStep hk hF {v} (countable_singleton v)] with h Wd
    cases e with
    | left => exact Wd.nL v rfl
    | right => exact Wd.nR v rfl
  filter_upwards [hn, N28_4Fin.sample_ray hk hF (id_law k) ((hA e).ray hk), ae_codeO (θ := ang e) hk hF hW hv] with h h1 ⟨j, h2⟩ h3 h' h4
  rw [← codeO_congr (N29_12Fin.fc_restrict le_top h4), h3, h2]
  show (stp _ W.1 v).Prefix (Ray.limitPath ⊤ v _)
  have h2' : ((ray F (ang e) v (id h)).addIndex j).sequence = ((ray F (ang e) v h).addIndex j).sequence := rfl
  rw [h2', h1.limitPath j v]
  exact stp_prefix h1 hW.ins.1

end IGBlueprint.Lib.N36_2Fin
