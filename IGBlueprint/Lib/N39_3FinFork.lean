import IGBlueprint.Lib.N39_3FinRead
import IGBlueprint.Lib.N27_1Q14Two
import IGBlueprint.Lib.N30_4FinCodEv
import IGBlueprint.Lib.N30_4FinCurStp

/-!
# Node 39.3: the field given the fork

`forkStep : ForkStep`. The two rays are stopped at the smaller of the duration and the exit from a stage which contains the ring
`V`. A fork in `V` is finished before this exit, so it is a function of the two records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin
open IGBlueprint.Lib.N27_3Fin (Rcd rcdAt hul rest)
open IGBlueprint.Lib.N27_1Q14 (cap exit_stop)
open IGBlueprint.Lib.N25_1Fin (Rg mem_around)

variable {d : AnnularTrial} {θ : ℝ} {z : ℂ}

/-- A stage which contains the ring `V`. -/
theorem exists_stage (hd : d.setup θ) {g : Ray} (hz : z ∈ d.seeds) (hg : Rg (.flow 2 0 0) (around d.A.base z) g) :
    ∃ n, ∀ v ∈ points d.V.base, v - z ∈ points (exhauster (around d.A.base z) n) := by
  have hc : IsCompact ((fun v => v - z) '' closure (points d.V.base)) :=
    ((bdd_base d.V).isCompact_closure).image (by fun_prop)
  have hV : closure (points d.V.base) ⊆ points d.A.base := by
    have h1 : closure (points d.V.base) ⊆ {v | d.V.lo ≤ ‖v‖ ∧ ‖v‖ ≤ d.V.hi} := by
      refine closure_minimal (fun v hv => ?_) ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      exact ⟨(mem_base.1 hv).1.le, (mem_base.1 hv).2.le⟩
    exact fun v hv => mem_base.2 ⟨hd.1.2.2.1.trans_le (h1 hv).1, (h1 hv).2.trans_lt hd.1.2.2.2⟩
  have hs : (fun v => v - z) '' closure (points d.V.base) ⊆ ⋃ k, points (exhauster (around d.A.base z) k) := by
    rw [hg.ex.2]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_around.2 (by simpa using hV hv)
  obtain ⟨n, hn⟩ := hc.elim_directed_cover (fun k => points (exhauster (around d.A.base z) k))
    (fun k => (exhauster (around d.A.base z) k).isOpen) hs (directed_of_isDirected_le (N22_1Fin.exhausts_mono hg.ex))
  exact ⟨n, fun v hv => hn ⟨v, subset_closure hv, rfl⟩⟩

/-- The fork of two records. -/
def fk (d : AnnularTrial) (z : ℂ) (r : Fin 2 → Rcd) : Fork := fun i => ((r i).2.prefixTo (d.duration i)).map (translate z)

/-- A Borel version. -/
def fk' (d : AnnularTrial) (z : ℂ) (r : Fin 2 → Rcd) : Fork := fun i =>
  (N26_1Fin.prefCurve (fun _ => d.duration i) (r i).2).map (translate z)

theorem measurable_fk' (d : AnnularTrial) (z : ℂ) : Measurable (fk' d z) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact measurable_map_tr.comp (measurable_const.prodMk ((N26_1Fin.measurable_prefCurve measurable_const).comp
    (measurable_snd.comp (measurable_pi_apply i))))

section

variable {g : Fin 2 → Ray} {n : ℕ}

/-- The capped time. -/
abbrev T (d : AnnularTrial) (z : ℂ) (n : ℕ) (i : Fin 2) : PlaneRay → ℝ := cap d.A.base z n (d.duration i)

theorem fk_eq (hg : ∀ i, Rg (.flow 2 0 0) (around d.A.base z) (g i)) :
    fk' d z (fun i => rcdAt (T d z n i) (g i n)) = fk d z fun i => rcdAt (T d z n i) (g i n) := by
  funext i
  have h1 := (hg i).adm n
  have h2 : (g i n).absolute (T d z n i (g i n)) ∈ N22_1Fin.Starts := by
    refine N22_1Fin.starts_of (N22_1Fin.good_absolute h1.good _) (h1.tendsto.comp ?_)
    exact tendsto_atBot_mono (fun t => min_le_right _ _) tendsto_id
  show (N26_1Fin.prefCurve _ ((g i n).absolute (T d z n i (g i n)))).map _ = _
  rw [N26_1Fin.prefCurve_eq _ h2]
  rfl

theorem time_of (hg : ∀ i, Rg (.flow 2 0 0) (around d.A.base z) (g i))
    (hn : ∀ v ∈ points d.V.base, v - z ∈ points (exhauster (around d.A.base z) n))
    (hs : d.stays z d.A.base d.V.base g) (i : Fin 2) : d.duration i ≤ Ray.endTime (around d.A.base z) (g i) n := by
  have h1 : (Ray.front d.A.base z (g i) (d.duration i)).finiteTrace ⊆ (· + z) '' points (exhauster (around d.A.base z) n) := by
    intro v hv
    refine ⟨v - z, hn v (hs.2 ?_), sub_add_cancel v z⟩
    rw [fork_union]
    exact mem_iUnion.2 ⟨i, hv⟩
  have h2 := (N30_3FinAdv.seen_sub_iff (hg i) ((hg i).ex.1 n).1 (hs.1 i)).1 h1
  rw [N30_4FinCur.en_eq (hg i) n] at h2
  exact h2.le

theorem joint_eq (hg : ∀ i, Rg (.flow 2 0 0) (around d.A.base z) (g i))
    (ht : ∀ i, d.duration i ≤ Ray.endTime (around d.A.base z) (g i) n) :
    (∀ i, T d z n i (g i n) = d.duration i) ∧ fk d z (fun i => rcdAt (T d z n i) (g i n)) = d.joint z d.A.base g := by
  have h1 : ∀ i, T d z n i (g i n) = d.duration i := fun i => min_eq_left (ht i)
  refine ⟨h1, funext fun i => ?_⟩
  show (((g i n).absolute (T d z n i (g i n))).prefixTo (d.duration i)).map _ = Ray.front d.A.base z (g i) (d.duration i)
  rw [N30_4FinCod.front_eq (hg i) (ht i), h1]
  congr 1
  exact N29_6Fin.prefixTo_congr (fun u hu => congrArg (g i n).η (min_eq_right hu)) le_rfl

theorem hul_eq (hg : ∀ i, Rg (.flow 2 0 0) (around d.A.base z) (g i))
    (ht : ∀ i, d.duration i ≤ Ray.endTime (around d.A.base z) (g i) n) :
    hul z (rcdAt (T d z n 0) (g 0 n)) ∪ hul z (rcdAt (T d z n 1) (g 1 n)) = (d.joint z d.A.base g).union := by
  have h1 : ∀ i, hul z (rcdAt (T d z n i) (g i n)) = (d.joint z d.A.base g i).finiteTrace := fun i => by
    have h3 : T d z n i (g i n) = d.duration i := min_eq_left (ht i)
    rw [← N27_3K1.Two.seen_cut (τ := T d z n i) (hg i) (h3.le.trans (ht i)), h3]
    rfl
  rw [h1, h1]
  rfl

end

theorem forkStep : ForkStep := by
  intro θ d hd z hz S hS hSg
  obtain ⟨Ω, _, P, h, γ, hO⟩ := exists_rays hd hz
  have hP := hO.2.2.1
  have hl := law_of hd hO
  have hp := base_proper hd.1.2.1
  have hdom : N27_3K1.Dom d.A.base 0 := ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2⟩
  obtain ⟨x₀, hx₀⟩ := (ae_rg hd hO).exists
  obtain ⟨n, hn⟩ := exists_stage hd hz (hx₀ 0)
  have H : N27_3K1.Two P 2 d.A.base 0 (fun _ => z) (d.angle θ) h γ n (T d z n) :=
    ⟨hdom, hO, fun i => exit_stop hO.1 hdom (hO.2.2.2.2.1 i) n _⟩
  obtain ⟨M, hM⟩ := H.split
  obtain ⟨M', hM', he, hG⟩ := N27_3K1.green_of_split (N42_1Fin.readSigma_le _) hl.1 hM
  have hM'' : Measurable M' := hM'.mono (N42_1Fin.readSigma_le _) le_rfl
  have hG' := H.green_recs hM'' he hG
  let F : Ω → (Fin 2 → Rcd) × Fld d.A.base := fun x => ((fun i => rcdAt (T d z n i) (γ x i n)), M' x)
  have hF : AEMeasurable F P := H.meas_recs.prodMk hM''.aemeasurable
  have : StandardBorelSpace (Fld d.A.base) := LQGMetric.standardBorelSpace_distOn _
  have : Nonempty (Fld d.A.base) := ⟨0⟩
  have hK := N22_1Fin.given_condDistrib hF hl.1
  have hch := N27_3K1.fib_char hdom.1.2 hK (A := points ∘ fun x => rest d.A.base (fun _ => z) fun i => rcdAt (T d z n i) (γ x i n))
    (ae_of_all _ fun x => ⟨(rest d.A.base _ _).isOpen, fun w hw => (interior_subset hw).1⟩) hG'
  let C : Set ((Fin 2 → Rcd) × Fld d.A.base) := {r | (∀ i, (r.1 i).1 = d.duration i) ∧ fk' d z r.1 ∈ S}
  have hC : MeasurableSet C := by
    have h1 : MeasurableSet {r : (Fin 2 → Rcd) × Fld d.A.base | ∀ i, (r.1 i).1 = d.duration i} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)) (measurableSet_singleton (d.duration i))
    exact h1.inter (((measurable_fk' d z).comp measurable_fst) hS)
  have hSV : ∀ a ∈ S, a.union ⊆ points d.V.base := fun a ha => by
    obtain ⟨-, b, hb, -, h1⟩ := hd.2.2.2.2.2.2.2.2.2.2.2.1 _ (hSg a ha)
    rwa [← Option.some.inj hb] at h1
  -- the event, read in the records
  have key : ∀ x, (∀ i, Rg (.flow 2 0 0) (around d.A.base z) (γ x i)) → F x ∈ C →
      (∀ i, d.duration i ≤ Ray.endTime (around d.A.base z) (γ x i) n) ∧ d.joint z d.A.base (γ x) ∈ S := fun x hg hx => by
    have h1 : ∀ i, d.duration i ≤ Ray.endTime (around d.A.base z) (γ x i) n := fun i => by
      have h2 : T d z n i (γ x i n) = d.duration i := hx.1 i
      rw [← h2]; exact min_le_right _ _
    refine ⟨h1, ?_⟩
    have h2 : fk' d z (fun i => rcdAt (T d z n i) (γ x i n)) ∈ S := hx.2
    rwa [fk_eq hg, (joint_eq hg h1).2] at h2
  refine ⟨Ω, _, P, h, _, _, F, _, C, hP, hl, hK, hC, ?_, ?_⟩
  · filter_upwards [ae_tst hd hz hO le_rfl, ae_rg hd hO] with x h1 h2
    rw [h1]
    constructor
    · intro hx
      obtain ⟨h3, h4⟩ := key x h2 hx
      exact ⟨_, h4, ite_eq_left ⟨fun i => ⟨n, h3 i⟩, hSV _ h4⟩⟩
    · rintro ⟨a, ha, h3⟩
      split_ifs at h3 with h4
      have h5 := joint_eq h2 (time_of h2 hn h4)
      refine ⟨h5.1, ?_⟩
      show fk' d z (fun i => rcdAt (T d z n i) (γ x i n)) ∈ S
      rw [fk_eq h2, h5.2, Option.some.inj h3]
      exact ha
  · filter_upwards [ae_tst hd hz hO le_rfl, ae_rg hd hO, hch] with x h1 h2 h6 hx
    obtain ⟨h3, h4⟩ := key x h2 hx
    refine ⟨_, h4, h1.trans (ite_eq_left ⟨fun i => ⟨n, h3 i⟩, hSV _ h4⟩), joint_compact h2, ?_, M' x, fun φ => ?_⟩
    · rw [← hul_eq h2 h3]
      exact ⟨_, .inl ⟨0, mem_insert _ _, rfl⟩⟩
    · rw [h6 φ]
      show charGaussian _ (greenCov (points (win (points d.A.base \ (hul z (rcdAt (T d z n 0) (γ x 0 n)) ∪
        hul z (rcdAt (T d z n 1) (γ x 1 n)))))) φ φ) = _
      rw [hul_eq h2 h3, win_sdiff _ (closed_union _)]

end IGBlueprint.Lib.N39_3Fin
