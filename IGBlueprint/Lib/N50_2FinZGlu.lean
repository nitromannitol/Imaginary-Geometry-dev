import IGBlueprint.Lib.N50_2FinZClk
import IGBlueprint.Lib.N50_2FinRlm
import IGBlueprint.Lib.N23_1SimpleLift

/-!
# Node 50.2, step `LastStep`: a clock from two pieces, and its path

`LvP c u J S a`: a clock for the component of `u` on the set `J` of times. `glue`: two such clocks which agree at one time give a clock `Lvl`.
`Lvl.exists_inc`: each level is reached at a time at which the clock increases. `exists_path`: a path with the values of the contour at these times
has a logarithm, which goes from `+∞` to `-∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (rm rm_anti)

variable {c : Contour} {u : ℂ} {α a b : ℝ → ℝ} {T s₀ : ℝ}

/-- **A clock on a set of times.** -/
structure LvP (c : Contour) (u : ℂ) (J S : Set ℝ) (a : ℝ → ℝ) : Prop where
  cont : ContinuousOn a J
  mono : MonotoneOn a J
  onto : ∀ s ∈ S, ∃ t ∈ J, a t = s
  same : ∀ t ∈ J, ∀ s ∈ J, a t = a s ↔ rm c u t = rm c u s

theorem rm_trc (c : Contour) (u : ℂ) (t s : ℝ) : rm (trc c u) 0 t = rm (trc c u) 0 s ↔ rm c u t = rm c u s := by
  constructor
  · intro h; ext w
    have h1 := trc_rm' c u (w - u) t
    have h2 := trc_rm' c u (w - u) s
    rw [sub_add_cancel] at h1 h2
    rw [← h1, h, h2]
  · intro h; ext w; rw [trc_rm', h, trc_rm']

/-- **Two clocks in one.** -/
theorem glue (har : c.atArea) (hm : ∀ t, c.η t = u ↔ t = c.through u) (hT : T < c.through u) (A : LvP c u (Iic T) (Iic s₀) a)
    (B : LvP c u (Ico T (c.through u)) (Ici s₀) b) (ea : a T = s₀) (eb : b T = s₀) : Lvl (trc c u) fun t => if t ≤ T then a t else b t := by
  set α : ℝ → ℝ := fun t => if t ≤ T then a t else b t with hα
  have hTT : T ∈ Iic T := mem_Iic.2 le_rfl
  have e1 : ∀ {t}, t ≤ T → α t = a t := fun h => ite_eq_left h
  have e2 : ∀ {t}, T ≤ t → α t = b t := fun {t} h => by
    rcases h.eq_or_lt with rfl | h
    · rw [e1 le_rfl, ea, eb]
    · exact ite_eq_right (not_le.2 h)
  have a1 : ∀ {t}, t ≤ T → α t ≤ s₀ := fun h => by rw [e1 h, ← ea]; exact A.mono h hTT h
  have b1 : ∀ {t}, T ≤ t → t < c.through u → s₀ ≤ α t := fun h h' => by rw [e2 h, ← eb]; exact B.mono ⟨le_rfl, hT⟩ ⟨h, h'⟩ h
  have key : ∀ {t s}, t ≤ s → s < c.through u → (α t = α s ↔ rm c u t = rm c u s) := fun {t s} hts hs => by
    rcases le_total s T with h | h
    · rw [e1 h, e1 (hts.trans h)]; exact A.same _ (hts.trans h) _ h
    rcases le_total T t with h' | h'
    · rw [e2 h, e2 h']; exact B.same _ ⟨h', hts.trans_lt hs⟩ _ ⟨h, hs⟩
    constructor
    · intro e
      have h1 := a1 h'
      have h2 := b1 h hs
      have h3 : a t = a T := by rw [← e1 h', ea]; linarith
      have h4 : b T = b s := by rw [← e2 h, eb]; linarith
      exact ((A.same _ h' _ hTT).1 h3).trans ((B.same _ ⟨le_rfl, hT⟩ _ ⟨h, hs⟩).1 h4)
    · intro e
      have h1 : rm c u t = rm c u T := Subset.antisymm (e ▸ rm_anti u h) (rm_anti u h')
      have h3 := (A.same _ h' _ hTT).2 h1
      have h4 := (B.same _ ⟨le_rfl, hT⟩ _ ⟨h, hs⟩).2 (h1.symm.trans e)
      rw [e1 h', h3, ea, ← eb, h4, e2 h]
  refine ⟨trc_area har u, fun t => ?_, ?_, ?_, fun s => ?_, fun {t s} ht hs => ?_⟩
  · rw [trc_through, ← hm t]; exact sub_eq_zero
  · rw [trc_through]
    have h1 : ContinuousOn α (Iic T ∪ Ico T (c.through u)) := by
      intro t ht
      have h1 : ContinuousWithinAt α (Iic T) t := by
        by_cases h : t ≤ T
        · exact (A.cont t h).congr (fun y hy => e1 hy) (e1 h)
        · refine continuousWithinAt_of_notMem_closure ?_
          rw [closure_Iic]; exact h
      have h2 : ContinuousWithinAt α (Ico T (c.through u)) t := by
        by_cases h : T ≤ t
        · have ht' : t ∈ Ico T (c.through u) := ht.elim (fun h' => ⟨h, lt_of_le_of_lt h' hT⟩) id
          exact (B.cont t ht').congr (fun y hy => e2 hy.1) (e2 h)
        · refine continuousWithinAt_of_notMem_closure fun h' => h ?_
          have := closure_mono Ico_subset_Icc_self h'
          rw [closure_Icc] at this; exact this.1
      exact h1.union h2
    rwa [Iic_union_Ico_eq_Iio hT] at h1
  · rw [trc_through]
    intro t ht s hs hts
    rcases le_total s T with h | h
    · rw [e1 h, e1 (hts.trans h)]; exact A.mono (hts.trans h) h hts
    rcases le_total T t with h' | h'
    · rw [e2 h, e2 h']; exact B.mono ⟨h', ht⟩ ⟨h, hs⟩ hts
    · exact (a1 h').trans (b1 h hs)
  · rw [trc_through]
    rcases le_total s s₀ with h | h
    · obtain ⟨t, ht, e⟩ := A.onto s h
      exact ⟨t, lt_of_le_of_lt ht hT, (e1 ht).trans e⟩
    · obtain ⟨t, ht, e⟩ := B.onto s h
      exact ⟨t, ht.2, (e2 ht.1).trans e⟩
  · rw [trc_through] at ht hs
    rw [rm_trc]
    rcases le_total t s with h | h
    · exact key h hs
    · rw [eq_comm, key h ht, eq_comm]

/-- **Each level is reached at a time of increase.** -/
theorem Lvl.exists_inc (H : Lvl c α) (s : ℝ) : ∃ t, Inc c α t ∧ α t = s := by
  set Z := {t | t < c.through 0 ∧ α t = s} with hZ
  obtain ⟨t₀, h1, h2⟩ := H.onto s
  obtain ⟨t₁, h3, h4⟩ := H.onto (s - 1)
  have hb : BddBelow Z := ⟨t₁, fun t ht => not_lt.1 fun h => by
    have := H.mono ht.1 h3 h.le
    rw [ht.2, h4] at this; linarith⟩
  have hn : Z.Nonempty := ⟨t₀, h1, h2⟩
  have hm : sInf Z < c.through 0 := (csInf_le hb ⟨h1, h2⟩).trans_lt h1
  have e : α (sInf Z) = s := by
    have h5 : ContinuousAt α (sInf Z) := H.cont.continuousAt (Iio_mem_nhds hm)
    have h6 := (h5.continuousWithinAt (s := Z)).mem_closure (csInf_mem_closure hn hb) (t := {s}) fun t ht => ht.2
    simpa using h6
  refine ⟨_, ⟨hm, ?_⟩, e⟩
  rintro ⟨x, y, hx, hy, hy', h⟩
  have h7 := H.mono (hx.trans hm) hm hx.le
  have h8 := H.mono hm hy' hy.le
  have h9 : α x = s := by rw [e] at h7 h8; exact le_antisymm h7 (h ▸ h8)
  exact absurd (csInf_le hb ⟨hx.trans hm, h9⟩) (not_le.2 hx)

/-- **The logarithm of the path of a clock.** -/
theorem exists_path (H : Lvl c α) {G : ℝ → ℂ} (hG : Continuous G) (hp : ∀ t, Inc c α t → c.η t = G (α t)) :
    ∃ S : ℝ → ℂ, Continuous S ∧ (∀ s, Complex.exp (S s) = G s) ∧ Tendsto (Complex.re ∘ S) atBot atTop ∧ Tendsto (Complex.re ∘ S) atTop atBot := by
  choose τ hτ eτ using H.exists_inc
  have hv : ∀ s, G s = c.η (τ s) := fun s => by rw [hp _ (hτ s), eτ]
  have hne : ∀ s, G s ≠ 0 := fun s h => (hτ s).1.ne ((H.mark _).1 ((hv s).symm.trans h))
  obtain ⟨S, hS, eS⟩ := N23_1.exists_logLift hG hne
  have hre : Complex.re ∘ S = fun s => Real.log ‖G s‖ := funext fun s => by
    show (S s).re = _; rw [← eS s, Complex.norm_exp, Real.log_exp]
  refine ⟨S, hS, eS, ?_, ?_⟩
  · rw [hre]
    refine Real.tendsto_log_atTop.comp ?_
    have h1 : Tendsto (fun t => ‖c.η t‖) atBot atTop := by
      have h2 := H.area.1.2.1
      have h3 : Tendsto c.η atBot (comap pt (𝓝 pole)) := tendsto_comap_iff.2 h2
      have h4 : comap pt (𝓝 pole) = coclosedCompact ℂ := OnePoint.comap_coe_nhds_infty
      rw [h4, coclosedCompact_eq_cocompact] at h3
      exact (tendsto_norm_cocompact_atTop (E := ℂ)).comp h3
    have h5 : Tendsto τ atBot atBot := by
      refine tendsto_atBot.2 fun M => ?_
      obtain ⟨t, ht, ht'⟩ : ∃ t, t < c.through 0 ∧ t ≤ M := ⟨min M (c.through 0 - 1), (min_le_right _ _).trans_lt (by linarith), min_le_left _ _⟩
      filter_upwards [eventually_lt_atBot (α t)] with s hs
      refine (not_lt.1 fun h => ?_ : τ s ≤ t).trans ht'
      have := H.mono ht (hτ s).1 h.le
      rw [eτ] at this; linarith
    refine (h1.comp h5).congr fun s => ?_
    rw [hv]; rfl
  · rw [hre]
    have h1 : Tendsto τ atTop (𝓝 (c.through 0)) := by
      refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun s => (hτ s).1.trans hx⟩
      obtain ⟨y, h2, h3⟩ := exists_between hx
      filter_upwards [eventually_gt_atTop (α y)] with s hs
      refine h2.trans (not_le.1 fun h => ?_)
      have := H.mono (hτ s).1 h3 h
      rw [eτ] at this; linarith
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => norm_pos_iff.2 (hne s)⟩)
    have h4 := ((H.area.1.1.tendsto _).comp h1).norm
    rw [(H.mark _).2 rfl, norm_zero] at h4
    exact h4.congr fun s => by rw [hv]; rfl

end IGBlueprint.Lib.N50_2Fin.LastZ
