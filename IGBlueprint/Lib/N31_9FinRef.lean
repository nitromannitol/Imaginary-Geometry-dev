import IGBlueprint.Lib.N31_7FinHeRay
import IGBlueprint.Lib.N30_5FinFam
import IGBlueprint.Lib.N30_5FinCodEv
import IGBlueprint.Lib.N30_5FinRanLat

/-!
# Node 31.9: the runs of finitely many complete rays over one field

`Ref`: rays `G i` from the points `u i`, as measurable functions of the field. `run N` completes the first `N` rays. `run_law`: the
conditional law of their integers given the geometries is a lattice law (node 30.5). `stage_*`: its plates are connected, increasing,
and leave every compact set. `lattice_touch`: a charge of the lattice is equal on two rays with a common point.
`run_shift`: shifts of the indices do not change the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_9Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N30_5Fin (famRun)

variable {U : Window} {m : ℂ → ℝ} {k θ : ℝ} {u : ℕ → ℂ} {G : ℕ → Fld U → Ray}

/-- Rays from countably many points as functions of one field. -/
structure Ref (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (u : ℕ → ℂ) (G : ℕ → Fld U → Ray) : Prop where
  mean : properMean U m
  flow : flowing k
  fit : (Background.proper U m).fits (sd k)
  meas : ∀ i, Measurable (G i)
  smp : ∀ i, RaySample (.proper U m) (sd k) (gffLaw U m) (u i) θ id (G i)

theorem exists_ref (hm : properMean U m) (hk : flowing k) (hf : (Background.proper U m).fits (sd k)) (θ : ℝ)
    (hu : ∀ i, u i ∈ points U) : ∃ G, Ref U m k θ u G := by
  choose G h1 h2 using fun i => N43_1Fin.ray_known IGBlueprint.n27_3 IGBlueprint.n28_3 hk hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (hu i) θ
  exact ⟨G, hm, hk, hf, h1, h2⟩

theorem Ref.comp (H : Ref U m k θ u G) (e : ℕ → ℕ) : Ref U m k θ (u ∘ e) (fun i => G (e i)) :=
  ⟨H.mean, H.flow, H.fit, fun _ => H.meas _, fun _ => H.smp _⟩

/-- The survey of the first `N` points. -/
def srv (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (u : ℕ → ℂ) (N : ℕ) : Survey N := ⟨.proper U m, sd k, fun i => u i, fun _ => θ⟩

/-- The run which completes the first `N` rays. -/
def run (m : ℂ → ℝ) (k θ : ℝ) (u : ℕ → ℂ) (G : ℕ → Fld U → Ray) (N : ℕ) : SurveyRun (srv U m k θ u N) N (Fld U) :=
  famRun (srv U m k θ u N) id fun f i => G i f

/-- The integer of a ray at its first exit. -/
def ix (u : ℕ → ℂ) (G : ℕ → Fld U → Ray) (f : Fld U) (i : ℕ) : ℤ := Ray.indices (around U (u i)) (G i f) 0

/-- The regular fields. -/
def Reg (k : ℝ) (u : ℕ → ℂ) (G : ℕ → Fld U → Ray) (f : Fld U) : Prop :=
  ∀ i, Rg (sd k) (around U (u i)) (G i f) ∧ ∀ n, (G i f n).passiveTo ((G i f n).exitTime (exhauster (around U (u i)) n))

theorem Ref.prob (H : Ref U m k θ u G) : IsProbabilityMeasure (gffLaw U m) := N31_3Fin.isProb_gffLaw H.mean

theorem Ref.reg (H : Ref U m k θ u G) : ∀ᵐ f ∂gffLaw U m, Reg k u G f :=
  ae_all_iff.2 fun i => (N31_3Fin.sample_rg H.flow H.mean (H.smp i)).and (N31_7Fin.ae_pas H.flow H.mean (H.smp i))

theorem Ref.law (H : Ref U m k θ u G) : HasLawOn (gffLaw U m) (id : Fld U → Fld U) (Background.proper U m).law := by
  have h1 : (gffLaw U m).map (id : Fld U → Fld U) = (Background.proper U m).law := by
    rw [Measure.map_id, Background.law, ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from H.mean.2.1)]; rfl
  exact ⟨aemeasurable_id, h1⟩

theorem Ref.same (H : Ref U m k θ u G) : SameField (.proper U m) k (gffLaw U m) u (fun _ => θ) id fun f i => G i f :=
  ⟨H.flow, H.fit, H.prob, H.law, H.smp⟩

theorem Ref.samples (H : Ref U m k θ u G) (N : ℕ) : (srv U m k θ u N).samples (gffLaw U m) id fun f i => G i f := by
  have := H.prob
  exact ⟨good H.flow, H.flow.2, Or.inl rfl, H.fit, H.prob, H.law, fun i => H.smp i,
    indep_graph (h := (id : Fld U → Fld U)) (γ := fun f (i : Fin N) => G i f) measurable_id
      (measurable_pi_iff.2 fun i => H.meas i)⟩

/-! ### The record and the integers -/

section Fam

variable {N : ℕ} {Ω : Type} {d : Survey N} {h : Ω → Fld d.b.U} {γ : Ω → Fin N → Ray} {x y : Ω}

theorem fam_J (hU : d.b.U ≠ ⊤) (i : Fin N) : (famRun d h γ).J x i = (γ x i 0).index (Ray.endTime (around d.b.U (d.z i)) (γ x i) 0) := by
  have h1 : (famRun d h γ).J x i = Request.index ⟨i, .full, false⟩ d.b.U d.z (γ x) - (famRun d h γ).origin x :=
    ite_eq_left (N30_5FinFam.fam_active i)
  have h2 : (famRun d h γ).origin x = 0 := ite_eq_right hU
  rw [h1, h2, sub_zero]
  rfl

theorem fam_shift {t : Fin N → ℤ} (ht : ∀ i, γ y i = (γ x i).addIndex (t i)) : (famRun d h γ).Z y = (famRun d h γ).Z x := by
  rw [N30_5FinFam.fam_Z, N30_5FinFam.fam_Z]
  refine congrArg List.ofFn (funext fun i => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  have h1 : N30_5FinFam.ixf d (γ y) i = N30_5FinFam.ixf d (γ x) i + t i := by
    show (γ y i 0).index (Ray.endTime _ (γ y i) 0) = (γ x i 0).index (Ray.endTime _ (γ x i) 0) + _
    rw [ht]
    exact N26_1Fin.index_addIndex _ _ _
  show Ray.addIndex (γ y i) (-N30_5FinFam.ixf d (γ y) i) = Ray.addIndex (γ x i) (-N30_5FinFam.ixf d (γ x) i)
  rw [h1, ht, N30_2Rec.ray_addIndex_addIndex]
  congr 1
  ring

theorem fam_law {d : Survey (N + 1)} {h : Ω → Fld d.b.U} {γ : Ω → Fin (N + 1) → Ray} [MeasurableSpace Ω] {P : Measure Ω}
    (hs : d.samples P h γ) (ho : d.ordinary) : ∃ K, Given P (famRun d h γ).Z (famRun d h γ).J K ∧
    ∀ᵐ x ∂P, latticeLaw d.p.r ((famRun d h γ).lattice x ((famRun d h γ).stages x)) (limitingCost d.b.U ((famRun d h γ).stages x))
      ((famRun d h γ).J x) (K ((famRun d h γ).Z x)) := by
  have h1 := N30_5Fin.familyLaw d P h γ hs ho
  have h2 : P.restrict (famRun d h γ).positive = P := by
    rw [show (famRun d h γ).positive = univ from eq_univ_of_forall fun x => ⟨0, N30_5FinFam.fam_active 0⟩, Measure.restrict_univ]
  unfold SurveyRun.terminalLaw at h1
  rwa [h2] at h1

theorem fam_stages (t : ℕ) (i : Fin N) :
    (famRun d h γ).stages x t i = (Ray.geometry d.b.U (d.z i) (γ x i) t).finiteTrace := by
  unfold SurveyRun.stages famRun
  simp only [↓reduceIte]

theorem fam_mono (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) (i : Fin N) :
    Monotone fun t => (famRun d h γ).stages x t i := by
  rw [N30_5FinFam.stages_eq hg]
  exact N30_5FinFam.pc_mono hg i

end Fam

theorem run_J (hU : U ≠ ⊤) (N : ℕ) (f : Fld U) (i : Fin N) : (run m k θ u G N).J f i = ix u G f i :=
  fam_J (d := srv U m k θ u N) (h := id) (γ := fun f i => G i f) hU i

/-- **The record does not see shifts of the indices.** -/
theorem run_shift (N : ℕ) {f g : Fld U} {t : ℕ → ℤ} (h : ∀ i, G i g = (G i f).addIndex (t i)) :
    (run m k θ u G N).Z g = (run m k θ u G N).Z f :=
  fam_shift (d := srv U m k θ u N) (h := id) (γ := fun f i => G i f) fun i => h i

/-- Two regular fields with the same geometries have the same records. -/
theorem run_same (N : ℕ) {f g : Fld U} (hf : Reg k u G f) (hg : Reg k u G g)
    (h : ∀ i, Ray.geometry U (u i) (G i f) = Ray.geometry U (u i) (G i g)) :
    (run m k θ u G N).Z g = (run m k θ u G N).Z f := by
  choose t ht using fun i => N31_7Fin.shift_of_code (hf i).1 (hg i).1 (hf i).2 (hg i).2 (N31_3Fin.code_of_geometry (h i))
  exact run_shift N ht

/-- **The law of the integers given the geometries.** -/
theorem Ref.run_law (H : Ref U m k θ u G) (N : ℕ) : ∃ K, Given (gffLaw U m) (run m k θ u G (N + 1)).Z (run m k θ u G (N + 1)).J K ∧
    ∀ᵐ f ∂gffLaw U m, latticeLaw (sd k).r ((run m k θ u G (N + 1)).lattice f ((run m k θ u G (N + 1)).stages f))
      (limitingCost U ((run m k θ u G (N + 1)).stages f)) ((run m k θ u G (N + 1)).J f) (K ((run m k θ u G (N + 1)).Z f)) :=
  fam_law (H.samples (N + 1)) rfl

/-! ### The plates -/

variable {N : ℕ} {f : Fld U}

theorem stages_eq (f : Fld U) (t : ℕ) (i : Fin N) :
    (run m k θ u G N).stages f t i = (Ray.geometry U (u i) (G i f) t).finiteTrace :=
  fam_stages (d := srv U m k θ u N) (h := id) (γ := fun f i => G i f) t i

theorem stage_mono (hf : Reg k u G f) (i : Fin N) : Monotone fun t => (run m k θ u G N).stages f t i :=
  fam_mono (d := srv U m k θ u N) (h := id) (γ := fun f i => G i f) (fun i => (hf i).1) i

/-- **The rays leave every compact set.** -/
theorem stage_out {z : ℂ} {g : Ray} (h : Rg (sd k) (around U z) g) {c : ℂ} {s : ℝ} (hs : 0 < s) (hc : closedBall c s ⊆ points U) :
    ∃ t₀, ∀ t ≥ t₀, ∃ y ∈ (Ray.geometry U z g t).finiteTrace, s ≤ dist y c := by
  have hcl : closure (points (ballWin (c - z) s)) = closedBall (c - z) s := by
    rw [N31_1Fin.points_ball, closure_ball _ hs.ne']
  have hW : insideCompactly (ballWin (c - z) s) (around U z) := by
    unfold insideCompactly
    rw [hcl]
    refine ⟨isCompact_closedBall _ _, fun v hv => N25_1Fin.mem_around.2 (hc ?_)⟩
    rw [mem_closedBall, dist_eq_norm] at hv ⊢
    rwa [show v + z - c = v - (c - z) by ring]
  obtain ⟨t₀, h₀⟩ := N25_1Fin.exists_level h.ex hW
  refine ⟨t₀, fun t ht => ?_⟩
  rw [h.geometry_trace]
  refine ⟨_, ⟨_, mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩, rfl⟩, ?_⟩
  have h1 : (g t).η (Ray.endTime (around U z) g t) ∉ points (exhauster (around U z) t) := (h.cons t).1.1
  by_contra hlt
  refine h1 (N22_1Fin.exhausts_mono h.ex ht (h₀ ?_))
  rw [hcl, mem_closedBall, dist_eq_norm]
  rw [not_le, dist_eq_norm] at hlt
  rw [show (g t).η (Ray.endTime (around U z) g t) - (c - z) = (g t).η (Ray.endTime (around U z) g t) + z - c by ring]
  exact hlt.le

/-! ### Rays with a common point -/

theorem range_conn (hf : Reg k u G f) (i : ℕ) : IsPreconnected (Ray.rangeAt U (u i) (G i f)) ∧ u i ∈ Ray.rangeAt U (u i) (G i f) :=
  ⟨isPreconnected_iUnion ⟨u i, mem_iInter.2 fun t => N30_5Fin.stage_seed (hf i).1 t⟩ fun t => N30_5Fin.stage_conn (hf i).1 t,
    mem_iUnion.2 ⟨0, N30_5Fin.stage_seed (hf i).1 0⟩⟩

/-- **A charge of the lattice is equal on two rays with a common point.** -/
theorem lattice_touch (hf : Reg k u G f) {E : ℕ → Plates N} {a : Charges N} (ha : a ∈ (run m k θ u G N).lattice f E)
    {i j : Fin N} {y : ℂ} (hi : y ∈ Ray.rangeAt U (u i) (G i f)) (hj : y ∈ Ray.rangeAt U (u j) (G j f)) : a i = a j := by
  refine ha.1.2.1 i j ⟨N30_5FinFam.fam_active i, N30_5FinFam.fam_active j, ?_⟩
  have hp : ∀ l, (run m k θ u G N).pieces f l = Ray.rangeAt U (u l) (G l f) := fun l => ite_eq_left (N30_5FinFam.fam_active l)
  obtain ⟨c1, z1⟩ := range_conn hf i
  obtain ⟨c2, z2⟩ := range_conn hf j
  have h1 : (Ray.rangeAt U (u i) (G i f) ∪ Ray.rangeAt U (u j) (G j f)) ⊆ ⋃ l, (run m k θ u G N).pieces f l :=
    union_subset ((hp i).symm ▸ subset_iUnion _ i) ((hp j).symm ▸ subset_iUnion _ j)
  exact (c1.union y hi hj c2).subset_connectedComponentIn (x := u j) (Or.inr z2) h1 (Or.inl z1)

/-- An exit point lies on the ray. -/
theorem exit_mem {z : ℂ} {g : Ray} (h : Rg (sd k) (around U z) g) {o x : ℂ} {r : ℝ} (he : exitsAt U z g o r x) :
    x ∈ Ray.rangeAt U z g := by
  obtain ⟨t, h1, h2, -, -⟩ := he
  refine (N30_5FinCod.mem_range h).2 (Or.inr ⟨t, sInf {n | t ≤ Ray.endTime (around U z) g n}, Nat.sInf_mem h1, ?_⟩)
  rw [← h2]
  show ((g _).absolute t).η t + z = _
  show (g _).η (min t t) + z = _
  rw [min_self]

/-- **Finitely many rays meet all others.** -/
theorem exists_hub (hf : Reg k u G f) {o : ℂ} {s : ℝ} (hu : ∀ i, u i ∈ ball o (2 * s)) (h : finiteExits U u (fun i => G i f) o s) :
    ∃ M : ℕ, ∀ i, ∃ j < M, ∃ y, y ∈ Ray.rangeAt U (u i) (G i f) ∧ y ∈ Ray.rangeAt U (u j) (G j f) := by
  obtain ⟨h1, h2⟩ := h
  choose x hx using fun i => h1 i (hu i)
  have h3 : (range x).Finite := h2.subset (range_subset_iff.2 fun i => ⟨i, hu i, hx i⟩)
  obtain ⟨T, hT⟩ := (h3.exists_finset_coe).imp fun S hS => hS
  choose! e he using fun y (hy : y ∈ range x) => hy
  refine ⟨T.sup e + 1, fun i => ⟨e (x i), Nat.lt_succ_of_le (Finset.le_sup (by
    rw [← Finset.mem_coe, hT]; exact mem_range_self i)), x i, exit_mem (hf i).1 (hx i), ?_⟩⟩
  have := exit_mem (hf (e (x i))).1 (hx (e (x i)))
  rwa [he (x i) (mem_range_self i)] at this

end IGBlueprint.Lib.N31_9Fin
