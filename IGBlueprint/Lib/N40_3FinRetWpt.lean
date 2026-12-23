import IGBlueprint.Lib.N40_3FinRetWal
import IGBlueprint.Lib.N40_3FinRetAsm
import IGBlueprint.Lib.N52_1FinBoxC

/-!
# Node 40.3: the contacts with a wall

`wallPart`: the contacts of a confined ray with a wall, after the last switch, have at most the dimension `gd` of the height
difference. After a switch the ray is a strand (`StrandPart`), and `line_bd` applies; without a switch it is an origin ray, and
the small gate pairs of node 52.1 for two origin rays apply. A confined ray does not cross a wall. The neighbourhoods of all
contacts have a countable subcover.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run step change sector_q_lt n40_2_rep planeVersion_spec originRay_spec)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N52_1Fin (typical_fine fineGates fineTest boxes)

variable {p : Seed} {K : ℝ}

/-- **A countable subcover.** If near every contact the common points have dimension at most `d`, then all of them have. -/
theorem dim_of_ld {x f : ℝ → ℂ} {a d : ℝ} (h : ∀ s t, a < t → f s = x t → LD d (ex f) (ex x) s t) :
    dimH (Complex.exp '' (x '' Ioi a ∩ range f)) ≤ ENNReal.ofReal d := by
  set C : Set (ℝ × ℝ) := {q | a < q.2 ∧ f q.1 = x q.2}
  have h1 : ∀ q : ℝ × ℝ, ∃ I J : Set ℝ, q ∈ C → I ∈ 𝓝 q.1 ∧ J ∈ 𝓝 q.2 ∧
      dimH (ex f '' I ∩ ex x '' J) ≤ ENNReal.ofReal d := fun q => by
    by_cases hq : q ∈ C
    · obtain ⟨I, hI, J, hJ, h2⟩ := h q.1 q.2 hq.1 hq.2
      exact ⟨I, J, fun _ => ⟨hI, hJ, h2⟩⟩
    · exact ⟨univ, univ, fun h => absurd h hq⟩
  choose I J hIJ using h1
  obtain ⟨t, ht, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := C) (f := fun q => I q ×ˢ J q)
    fun q hq => mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (hIJ q hq).1 (hIJ q hq).2.1)
  have hsub : Complex.exp '' (x '' Ioi a ∩ range f) ⊆ ⋃ q ∈ t, ex f '' I q ∩ ex x '' J q := by
    rintro _ ⟨_, ⟨⟨r, hr, rfl⟩, s, hs⟩, rfl⟩
    obtain ⟨q, hq, h3⟩ := mem_iUnion₂.1 (hcov (show ((s, r) : ℝ × ℝ) ∈ C from ⟨hr, hs⟩))
    exact mem_iUnion₂.2 ⟨q, hq, ⟨s, h3.1, congrArg Complex.exp hs⟩, r, h3.2, rfl⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_bUnion hc]
  exact iSup₂_le fun q hq => (hIJ q (ht hq)).2.2

/-- **The dichotomy for two origin rays.** -/
theorem ray_bd (hp : p.good) (hk : p.q < 4) {α β : ℝ} (h0 : 0 < |α - β|) (hπ : |α - β| < π) :
    ∀ᵐ h ∂wpField p.r, ∀ s t, wl p α h.rep s = wl p β h.rep t →
      Bd (gd p.q (|α - β| * chi p.q)) (ex (wl p α h.rep)) (ex (wl p β h.rep)) s t := by
  have hΦ := planeVersion_spec hp hk
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have hχ := chi_pos' hf
  choose S hS using fun α => exists_wall hp hk α
  have := isProb_plaw hp
  have hγ : Measurable fun h : PlaneField => (![S α h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS α).1.meas
      · exact (hS β).1.meas
  have hg : conicPair p (plaw p) ![α, β] id fun h => ![S α h, S β h] :=
    ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS α).1.sample
      · exact (hS β).1.sample, indep_graph measurable_id hγ⟩
  have h1 := boxes hp hk (plaw p) ![α, β] id (fun h => ![S α h, S β h]) hg _ (typical_fine (fineGates hf))
  filter_upwards [of_plaw hp h1, ae_wl hp hk hS α, ae_wl hp hk hS β, of_plaw hp (hS α).1.seq, of_plaw hp (hS β).1.seq,
    of_plaw hp (ae_con hp hk hΦ α), of_plaw hp (ae_con hp hk hΦ β)] with h a1 a2 a3 ⟨i, a4⟩ ⟨j, a5⟩ a6 a7 s t hst
  rw [a2.1, a3.1] at hst ⊢
  obtain ⟨⟨O, f, hr⟩, hb⟩ := a1 0 0 s t hst
  set A := (sheets p α (S α h.rep) 0).project 0 with hA
  set B := (sheets p β (S β h.rep) 0).project 0 with hB
  have eA : A = Passage.fromRay ⊤ 0 (S α h.rep) p α 0 := (N29_1.fromRay_plane p.r _ _ _ _).symm
  have eB : B = Passage.fromRay ⊤ 0 (S β h.rep) p β 0 := (N29_1.fromRay_plane p.r _ _ _ _).symm
  have pA : IsPath A := by rw [eA, a4]; exact a6.isPath
  have pB : IsPath B := by rw [eB, a5]; exact a7.isPath
  have hsA : s ∈ A.I := by
    rw [eA]
    have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S α h.rep) := by rw [a4, a6.alive]; trivial
    exact this
  have htB : t ∈ B.I := by
    rw [eB]
    have : t ∈ N25_6Fin.Alive (around ⊤ 0) (S β h.rep) := by rw [a5, a7.alive]; trivial
    exact this
  have hoff : B.offset - A.offset = (α - β) * chi p.q := by
    change (-β * p.σ - (0 : ℤ) * p.r) - (-α * p.σ - (0 : ℤ) * p.r) = (α - β) * p.σ
    push_cast; ring
  have e1 : |(α - β) * chi p.q| = |α - β| * chi p.q := by rw [abs_mul, abs_of_pos hχ]
  have key : Bd (gd p.q (|α - β| * chi p.q)) A.pos B.pos s t := by
    rw [← e1]
    exact bd_of_box (fun _ => Subset.rfl) hf pA pB hsA htB hr hb hoff
      (by rw [e1]; positivity) (by rw [e1]; exact mul_lt_mul_of_pos_right hπ hχ)
  have c1 : A.pos = ex (lf p S h.rep α 0) := prj_zero _
  have c2 : B.pos = ex (lf p S h.rep β 0) := prj_zero _
  rwa [c1, c2] at key

/-- A plan which has not changed has its first angle. -/
theorem angle_of_nil {θ₀ : ℝ} {v : List (PlaneStop × ℝ)} {h : PlaneField} (hs : (run ⟨θ₀, v⟩ p h).stages = []) :
    (run ⟨θ₀, v⟩ p h).angle = θ₀ := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v j ih =>
    obtain ⟨T, θ⟩ := j
    have e : run ⟨θ₀, v ++ [(T, θ)]⟩ p h = step p h (run ⟨θ₀, v⟩ p h) (T, θ) := run_snoc
    rw [e] at hs ⊢
    rcases hd : (run ⟨θ₀, v⟩ p h).done with _ | _
    · rcases hT : T (run ⟨θ₀, v⟩ p h).stages (run ⟨θ₀, v⟩ p h).e with _ | s
      · rw [step_none hd hT] at hs ⊢; exact ih hs
      · rw [step_some hd hT, change_stages] at hs
        simp at hs
    · rw [step_done hd] at hs ⊢; exact ih hs

theorem wall_near {α φ : ℝ} (hα : α ∈ ({π/2, 3*π/2} : Set ℝ)) (hφ : φ ∈ strictAngles) : 0 < |α - φ| ∧ |α - φ| < π := by
  obtain ⟨h1, h2⟩ := hφ
  rcases hα with rfl | rfl
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith

/-- **The contacts with a wall.** -/
theorem wallPart (h1 : StrandPart) : WallPart := by
  intro K p u hp hu α hα
  have hg := hp.2.2.1
  have hq := sector_q_lt hp
  have hk : flowing p.q := flowing_of hg hq
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 N29_12Fin.frozen27_5 @N28_2Proof.n28_2 hk
  choose S hS using fun α => exists_wall hg hq α
  let A : Set ℝ := insert u.first {x | x ∈ u.changes.map Prod.snd}
  have hA : A.Countable := (List.finite_toSet _).countable.insert _
  have hAs : ∀ φ ∈ A, φ ∈ strictAngles := by
    rintro φ (rfl | hφ)
    · exact hu.1
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hφ
      exact (hu.2 j hj).2
  have h3 := (ae_ball_iff hA).2 fun φ hφ => of_plaw hg (line_bd hg hk hG hF (planeVersion_spec hg hq)
    (fun α => (hS α).1) 0 (wall_near hα (hAs φ hφ)).1 (wall_near hα (hAs φ hφ)).2)
  have h4 := ray_bd hg hq (wall_near hα hu.1).1 (wall_near hα hu.1).2
  filter_upwards [h1 K p u hp hu hk hG F hF 0, h3, h4, ae_wl hg hq hS α, ae_ln n40_2_rep hp hu, ae_lines hp]
    with h a1 a3 a4 a5 a6 a7 hband a ha
  set c := run u p h.rep with hc
  refine dim_of_ld fun s t hat hst => ?_
  have hb : Bd (gd p.q (|α - c.angle| * p.σ)) (ex (wl p α h.rep)) (ex c.e.tipLog) s t := by
    by_cases hne : c.stages = []
    · have e1 : c.angle = u.first := angle_of_nil hne
      have e2 : c.e.tipLog = wl p u.first h.rep := by
        rw [← a6.pos]
        show (sheets p c.angle c.e.sequence 0).pos = _
        rw [e1, show c.e = _ from start_of_nil hne]; rfl
      rw [e2] at hst ⊢
      rw [e1]
      exact a4 s t hst
    · have hφ : c.angle ∈ A := by
        rcases angle_mem (p := p) (h := h.rep) u with h4 | ⟨j, hj, h4⟩
        · rw [hc, h4]; exact mem_insert _ _
        · rw [hc, h4]; exact mem_insert_of_mem _ (List.mem_map_of_mem hj)
      have h5 := a3 _ hφ _ t (a1 hne t fun i hi => (ha i hi).trans_lt hat) s (by rw [← a5.1]; exact hst)
      rwa [← a5.1] at h5
  refine hb.resolve_left fun hsw => ?_
  have hside : range c.e.tipLog ⊆ closure (upSet (wl p α h.rep)) ∨ range c.e.tipLog ⊆ closure (downSet (wl p α h.rep)) := by
    rcases hα with rfl | rfl
    · exact Or.inl (range_subset_iff.2 fun t => (hband t).1)
    · exact Or.inr (range_subset_iff.2 fun t => (hband t).2)
  refine no_cross_of_side a5.2 a6.line.cont (z := 0) hst hside ?_
  rwa [prj_zero, prj_zero]

end IGBlueprint.Lib.N40_3Fin
