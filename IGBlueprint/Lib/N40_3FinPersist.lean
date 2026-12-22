import IGBlueprint.Lib.N40_3FinPerCor
import IGBlueprint.Lib.N40_3FinPerBas
import IGBlueprint.Lib.N40_3FinRecruit

/-!
# Node 40.3: persistence of the helpers

`persistPart`: after its last change the switched ray never leaves a fresh ordinary ray of its angle which it has followed into
a point. `old_plan`: at every time which is not a change the run is a strand for an angle of the plan. Induction over the
changes of the plan: before the new change the run is the shorter one; after it, a contact is with a place at which the run is
already known to be a strand (`stick_of`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_3Per
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N40_3Fin hiding sd Rd
open IGBlueprint.Lib.N40_2Rep (run runF Choice choice_jointDisk)

variable {p : Seed} {K : ℝ} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}

/-- The angles of a plan. -/
def angs (u : StrictPlan) : Set ℝ := insert u.first {x | x ∈ u.changes.map Prod.snd}

/-- A list of the angles of a plan on all sheets. -/
theorem exists_list (p : Seed) (u : StrictPlan) : ∃ A : ℕ → ℝ, ∀ ψ ∈ angs u, ∀ n : ℤ, ∃ i, A i = trn p ψ n := by
  have h1 : (image2 (trn p) (angs u) univ).Countable := (angles_countable u).image2 countable_univ _
  obtain ⟨A, hA⟩ := h1.exists_eq_range ⟨_, mem_image2_of_mem (mem_insert _ _) (mem_univ 0)⟩
  exact ⟨A, fun ψ hψ n => by
    have h2 : trn p ψ n ∈ range A := hA ▸ mem_image2_of_mem hψ (mem_univ n)
    exact h2⟩

/-- **Persistence for one plan**, if the past of its run is known. -/
theorem persist_plan (hp : p.sector K) {u : StrictPlan} (hu : u.valid) (hF : PlaneVersion (sd p.q) F) (w : ℂ) :
    ∀ᵐ x ∂wpField p.r, ∀ a, (∃ i ∈ (run u p x.rep).stages, i.2 = a) → (∀ i ∈ (run u p x.rep).stages, i.2 ≤ a) →
      (∀ y < a, (∀ i ∈ (run u p x.rep).stages, i.2 ≠ y) → ∃ ψ ∈ angs u, Fl (U := ⊤) hk hG F ψ w p x.rep (run u p x.rep).e.tipLog y) →
        (∀ s > a, Stick hk hG F (run u p x.rep).angle w x.rep (run u p x.rep).e.tipLog s) ∧
          ∀ s > a, Fl (U := ⊤) hk hG F (run u p x.rep).angle w p x.rep (run u p x.rep).e.tipLog s := by
  let G : CircleWord → DiskField → Radial := fun a h => IGBlueprint.jointDisk p.q p.b ((p.C, a), h)
  have hch : Choice p G := choice_jointDisk (p := p) hp.2.2.1.1
  obtain ⟨𝒩, h𝒩, hN, hNL⟩ := landings
  obtain ⟨A, hA⟩ := exists_list p u
  filter_upwards [ae_pools hp.2.2.1 hk hG h𝒩 hN A, ae_all_iff.2 fun i => ae_charts hp.2.2.1 hk hG hF (A i) w,
    run_self hp hk hch hu h𝒩 hN, run_noret hp hch hu, run_new (hk := hk) (hG := hG) hp hu hF w, run_off hp hch hu,
    recruitPart K p u hp hu hk hG F hF w, ae_fl hp hch hu, ae_ln N40_2Rep.n40_2_rep hp hu]
    with x a1 a2 a3 a4 a5 a6 a7 a8 a9 a ha hla hold
  have hne : (run u p x.rep).stages ≠ [] := by obtain ⟨i, hi, -⟩ := ha; exact List.ne_nil_of_mem hi
  have hlt : ∀ s > a, ∀ i ∈ (run u p x.rep).stages, i.2 < s := fun s hs i hi => (hla i hi).trans_lt hs
  have hgp := goodPlane_of_nice a8.gen a8.ne a8.nice
  have hang : (run u p x.rep).angle ∈ angs u := angle_in (p := p) u x.rep
  have H : Known hk hG F (run u p x.rep).angle w 𝒩 A x.rep (run u p x.rep).e (run u p x.rep).stages a :=
    { pools := a1
      charts := a2
      plane := hgp
      line := a9.line
      exp := fun t => N29_1.exp_tipLog ((a8.gen t).2.2.2 t le_rfl).2.1 (a8.ne t)
      range := fun t => by
        have h1 : (run u p x.rep).e.X (t + ((0 : NNReal) : ℝ)) ∈ Icc 0 (2 * π) := (hgp.passive t).2.1
        rwa [NNReal.coe_zero, add_zero] at h1
      last := hla
      self := fun s hs => a3 hne s (hlt s hs)
      noret := fun s hs => a4 hne s (hlt s hs)
      new := fun s hs => a5 hne s (hlt s hs)
      free := fun r hr ε hε => by
        obtain ⟨q, q1, q2, -, q3⟩ := a6 hne r (fun i hi => (hla i hi).trans hr) ε hε
        exact ⟨q, q1, q2, q3⟩
      start := a7 a ha hla }
  have h1 := stick_of hN hNL H hang hA hold ha
  refine ⟨h1, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := hA _ hang 0
  have hi : A i = (run u p x.rep).angle := by rw [hi]; simp [trn]
  exact strand_after (hi ▸ a2 i) (fun r _ => a9.line.cont.continuousAt) h1 (a7 a ha hla) hs

/-- **Every run is a strand** at every time which is not a change. -/
theorem old_plan (hp : p.sector K) (hF : PlaneVersion (sd p.q) F) (w : ℂ) {θ₀ : ℝ} (v : List (PlaneStop × ℝ))
    (hu : (⟨θ₀, v⟩ : StrictPlan).valid) :
    ∀ᵐ x ∂wpField p.r, ∀ y, (∀ i ∈ (run ⟨θ₀, v⟩ p x.rep).stages, i.2 ≠ y) →
      ∃ ψ ∈ angs ⟨θ₀, v⟩, Fl (U := ⊤) hk hG F ψ w p x.rep (run ⟨θ₀, v⟩ p x.rep).e.tipLog y := by
  induction v using List.reverseRecOn with
  | nil =>
    filter_upwards [base_fl (hk := hk) (hG := hG) hp.2.2.1 hF θ₀ w, ae_ln N40_2Rep.n40_2_rep hp hu] with x a1 a2 y _
    have h5 : (run ⟨θ₀, []⟩ p x.rep).e.tipLog = wl p θ₀ x.rep := a2.pos.symm
    exact ⟨θ₀, mem_insert _ _, by rw [h5]; exact a1 y⟩
  | append_singleton v j ih =>
    obtain ⟨T, θ⟩ := j
    have hu' : (snoc θ₀ v T θ).valid := hu
    have hv := (snoc_valid.1 hu').1
    have hsub : angs ⟨θ₀, v⟩ ⊆ angs ⟨θ₀, v ++ [(T, θ)]⟩ := by
      rintro ψ (rfl | hψ)
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ?_
        show ψ ∈ (v ++ [(T, θ)]).map Prod.snd
        rw [List.map_append]; exact List.mem_append_left _ hψ
    filter_upwards [ih hv, persist_plan (hk := hk) (hG := hG) hp hu hF w] with x a1 a2 y hy
    have h1 : run ⟨θ₀, v ++ [(T, θ)]⟩ p x.rep = _ := run_snoc (θ₀ := θ₀) (v := v) (T := T) (θ := θ)
    rcases hd : (run ⟨θ₀, v⟩ p x.rep).done with _ | _
    · rcases hT : T (run ⟨θ₀, v⟩ p x.rep).stages (run ⟨θ₀, v⟩ p x.rep).e with _ | s
      · rw [step_none hd hT] at h1
        rw [h1] at hy ⊢
        obtain ⟨ψ, h2, h3⟩ := a1 y hy
        exact ⟨ψ, hsub h2, h3⟩
      · rw [step_some hd hT] at h1
        have hst : (run ⟨θ₀, v ++ [(T, θ)]⟩ p x.rep).stages = (run ⟨θ₀, v⟩ p x.rep).stages ++ [((run ⟨θ₀, v⟩ p x.rep).angle, s)] := by
          rw [h1]; exact change_stages _ _
        have hlt := (snoc_valid.1 hu').2.1.2.1 _ _ s hT
        have hmem : ((run ⟨θ₀, v⟩ p x.rep).angle, s) ∈ (run ⟨θ₀, v ++ [(T, θ)]⟩ p x.rep).stages := by rw [hst]; simp
        have hold : ∀ y < s, (∀ i ∈ (run ⟨θ₀, v ++ [(T, θ)]⟩ p x.rep).stages, i.2 ≠ y) → ∃ ψ ∈ angs ⟨θ₀, v ++ [(T, θ)]⟩,
            Fl (U := ⊤) hk hG F ψ w p x.rep (run ⟨θ₀, v ++ [(T, θ)]⟩ p x.rep).e.tipLog y := fun y hys hy => by
          obtain ⟨ψ, h2, h3⟩ := a1 y fun i hi => hy i (by rw [hst]; exact List.mem_append_left _ hi)
          refine ⟨ψ, hsub h2, h3.congr ?_⟩
          filter_upwards [eventually_lt_nhds hys] with r hr
          rw [h1]; exact tipLog_change _ hr
        rcases lt_trichotomy y s with h2 | h2 | h2
        · exact hold y h2 hy
        · exact absurd h2.symm (hy _ hmem)
        · refine ⟨_, angle_in (p := p) _ x.rep, (a2 s ⟨_, hmem, rfl⟩ (fun i hi => ?_) hold).2 y h2⟩
          rw [hst] at hi
          rcases List.mem_append.1 hi with hi | hi
          · exact (hlt i hi).le
          · rw [List.mem_singleton.1 hi]
    · rw [step_done hd] at h1
      rw [h1] at hy ⊢
      obtain ⟨ψ, h2, h3⟩ := a1 y hy
      exact ⟨ψ, hsub h2, h3⟩

end IGBlueprint.Lib.N40_3Per

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint.Lib.N40_3Per

/-- **Persistence** of node 40.3. -/
theorem persistPart : PersistPart := by
  intro K p u hp hu hk hG F hF w
  filter_upwards [persist_plan (hk := hk) (hG := hG) hp hu hF w, old_plan (hk := hk) (hG := hG) hp hF w u.changes hu]
    with x a1 a2 hne t ht
  obtain ⟨a, ⟨i, hi, hia⟩, hmax⟩ := exists_last hne
  exact (a1 a ⟨i, hi, hia⟩ hmax fun y _ hy => a2 y hy).1 t (hia ▸ ht i hi)

end IGBlueprint.Lib.N40_3Fin
