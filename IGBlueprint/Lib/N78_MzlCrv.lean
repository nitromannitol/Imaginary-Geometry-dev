import IGBlueprint.Lib.N78_MzaLin
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N47_3FinCrv

/-!
# Node 78.1, `cx_mass`, `MovingPart`: a run of the line is a run in the lens

`M = (A.map f).join T` is the observed line, `A` the curve in the closed half plane, `f` the map of the lens, `P` the open lens in the plane, `Hd` the held path. `Lns` lists what is used. `exists_run`:
where the line `M` is read as `f (G s)` at the times `u s`, the points `G s` run along `A` at times `σ s`, in the same direction. There is one clock `g` with `g (σ s) = u s` for all runs.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzl
open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

/-- The line `M`, its part `A` in the lens and its part `T` after the lens. -/
structure Lns (f : SphereMap) (A T M : Curve) (P Hd : Set Sph) : Prop where
  cont : ContinuousOn f (closure half)
  shut : A.trace ⊆ closure half
  eq : M = (A.map f).join T
  link : (A.map f).finish = T.start
  into : ∀ z ∈ half, f z ∈ P
  inj : InjOn f half
  bank : ∀ z ∈ closure half, z ∉ half → f z ∈ Hd
  apart : Disjoint P Hd
  after : Disjoint T.trace P
  ends : M.start ≠ M.finish
  free : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ u ∈ Ioo a b, M.run u ∉ Hd
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ v ∈ Ioo a b, A.run v ∈ half
  move : A.start ≠ A.finish

variable {f : SphereMap} {A T M : Curve} {P Hd : Set Sph}

/-- **The clock** of the part in the lens. -/
theorem Lns.clock (h : Lns f A T M P Hd) : ∃ (θ : ℝ) (g : ℝ → ℝ), θ ∈ Icc (0 : ℝ) 1 ∧ StrictMonoOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 θ) ∧
    (∀ v ∈ Icc 0 θ, ∃ u ∈ Icc (0 : ℝ) 1, g u = v) ∧ (∀ u ∈ Icc (0 : ℝ) 1, f (A.run u) = M.run (g u)) ∧ ∀ v ∈ Icc θ 1, M.run v ∈ T.trace := by
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split h.link
  rw [← h.eq] at e1 e2
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, A.run u ∈ closure half := fun u hu => h.shut ⟨u, hu, rfl⟩
  have hT : ∀ v ∈ Icc θ 1, M.run v ∈ T.trace := fun v hv => by
    rw [← e2, N47_3Fin.trace_part M hθ.1 hθ.2 le_rfl]; exact mem_image_of_mem _ hv
  have h0 : 0 < θ := by
    refine lt_of_le_of_ne hθ.1 fun h0 => ?_
    obtain ⟨v, hv, hv'⟩ := h.dense 0 1 le_rfl zero_lt_one le_rfl
    obtain ⟨φ, f1, f2, f3, f4, f5, -⟩ := N78_MxpB.ThroughMap.map_clock (h.cont.mono h.shut)
    have hv1 : v ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hv
    have h1 : f (A.run v) ∈ (M.part 0 θ).trace := by
      rw [e1, ← f5 v hv1]; exact ⟨_, f2 hv1, rfl⟩
    rw [N47_3Fin.trace_part M le_rfl hθ.1 hθ.2, ← h0, Icc_self, image_singleton] at h1
    have h2 : f (A.run v) ∈ T.trace := by rw [h1]; exact hT 0 ⟨h0.ge, zero_le_one⟩
    exact disjoint_left.1 h.after h2 (h.into _ hv')
  obtain ⟨g, g1, g2, g3, g4⟩ := N78_Mza.exists_time h.ends (h.cont.mono h.shut) le_rfl h0 hθ.2 e1.symm
  refine ⟨θ, g, hθ, fun a ha b hb hab => ?_, g2, g3, g4, hT⟩
  refine lt_of_le_of_ne (g1 ha hb hab.le) fun he => ?_
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  have hc : ∀ v ∈ Icc a b, f (A.run v) = f (A.run a) := fun v hv => by
    rw [g4 v (hs hv), g4 a ha]
    exact congrArg M.run (le_antisymm ((g1 (hs hv) hb hv.2).trans he.ge) (g1 ha (hs hv) hv.1))
  obtain ⟨v, hv, hv'⟩ := h.dense a b ha.1 hab hb.2
  have hall : ∀ w ∈ Icc a b, A.run w ∈ half := fun w hw => by
    by_contra hn
    have h1 := h.bank _ (hin w (hs hw)) hn
    rw [hc w hw, ← hc v (Ioo_subset_Icc_self hv)] at h1
    exact disjoint_left.1 h.apart (h.into _ hv') h1
  obtain ⟨r, hr, hr'⟩ := N49_5Fin.run_moves h.move ha.1 hab hb.2
  exact hr' (h.inj (hall r hr) (hall a ⟨le_rfl, hab.le⟩) (hc r hr))

theorem mono_cont {f : ℝ → ℝ} {a b c d : ℝ} (hm : StrictMonoOn f (Icc a b)) (hf : MapsTo f (Icc a b) (Icc c d)) (hs : ∀ v ∈ Icc c d, ∃ u ∈ Icc a b, f u = v) :
    ContinuousOn f (Icc a b) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have h1 : Monotone (fun x : Icc a b => (⟨f x, hf x.2⟩ : Icc c d)) := fun x y hxy => hm.monotoneOn x.2 y.2 hxy
  have h2 : Function.Surjective (fun x : Icc a b => (⟨f x, hf x.2⟩ : Icc c d)) := fun y => by
    obtain ⟨x, hx, e⟩ := hs y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact continuous_subtype_val.comp (h1.continuous_of_surjective h2)

/-- **A run of the line is a run in the lens.** -/
theorem Lns.exists_run (h : Lns f A T M P Hd) : ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, f (A.run u) = M.run (g u)) ∧ ∀ (s₀ s₁ : ℝ) (G : ℝ → Sph) (u : ℝ → ℝ), ContinuousOn G (Ioo s₀ s₁) →
    (∀ s ∈ Ioo s₀ s₁, G s ∈ closure half) → ContinuousOn u (Ioo s₀ s₁) → InjOn u (Ioo s₀ s₁) → (∀ s ∈ Ioo s₀ s₁, u s ∈ Icc (0 : ℝ) 1 ∧ M.run (u s) = f (G s)) →
      ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioo s₀ s₁) ∧ ∀ s ∈ Ioo s₀ s₁, σ s ∈ Icc (0 : ℝ) 1 ∧ g (σ s) = u s ∧ A.run (σ s) = G s := by
  obtain ⟨θ, g, hθ, g1, g2, g3, g4, hT⟩ := h.clock
  refine ⟨g, g1, mono_cont g1 g2 g3, fun u hu => ⟨(g2 hu).1, (g2 hu).2.trans hθ.2⟩, g4, fun s₀ s₁ G u hG hGin hu hi hr => ?_⟩
  -- a dense set of good points
  have hd : ∀ c d : ℝ, s₀ < c → c < d → d < s₁ → ∃ s ∈ Icc c d, G s ∈ half := by
    intro c d h1 h2 h3
    have hs : Icc c d ⊆ Ioo s₀ s₁ := fun z hz => ⟨h1.trans_le hz.1, hz.2.trans_lt h3⟩
    have hc := hs (left_mem_Icc.2 h2.le)
    have hd := hs (right_mem_Icc.2 h2.le)
    have hne : u c ≠ u d := fun he => h2.ne (hi hc hd he)
    obtain ⟨w, hw, hw'⟩ := h.free (min (u c) (u d)) (max (u c) (u d)) (le_min (hr c hc).1.1 (hr d hd).1.1) (min_lt_max.2 hne) (max_le (hr c hc).1.2 (hr d hd).1.2)
    have hsub : uIcc (u c) (u d) ⊆ u '' uIcc c d := intermediate_value_uIcc (by rw [uIcc_of_le h2.le]; exact hu.mono hs)
    obtain ⟨s, hs', rfl⟩ := hsub (Ioo_subset_Icc_self hw)
    rw [uIcc_of_le h2.le] at hs'
    refine ⟨s, hs', ?_⟩
    by_contra hn
    exact hw' ((hr s (hs hs')).2 ▸ h.bank _ (hGin s (hs hs')) hn)
  -- a property of the points which is open cannot hold off the good points
  have hopen : ∀ p : ℝ → Prop, (∀ s ∈ Ioo s₀ s₁, ¬ p s → ∀ᶠ y in 𝓝 s, ¬ p y) → (∀ s ∈ Ioo s₀ s₁, G s ∈ half → p s) → ∀ s ∈ Ioo s₀ s₁, p s := by
    intro p h1 h2 s hs
    by_contra hn
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h1 s hs hn)
    set r := min δ (s₁ - s) with hr'
    have r0 : 0 < r := lt_min hδ (by linarith [hs.2])
    have r1 : r ≤ δ := min_le_left _ _
    have r2 : r ≤ s₁ - s := min_le_right _ _
    obtain ⟨y, hy, hy'⟩ := hd (s + r / 4) (s + r / 2) (by linarith [hs.1]) (by linarith) (by linarith)
    exact h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]) (h2 y ⟨by linarith [hy.1, hs.1], by linarith [hy.2]⟩ hy')
  have hle : ∀ s ∈ Ioo s₀ s₁, u s ≤ θ := by
    refine hopen (fun s => u s ≤ θ) (fun s hs hn => ?_) fun s hs hG' => ?_
    · have h1 : ContinuousAt u s := hu.continuousAt (Ioo_mem_nhds hs.1 hs.2)
      exact (h1.eventually_const_lt (not_le.1 hn)).mono fun y hy => not_le.2 hy
    · by_contra hn
      have h1 := hT (u s) ⟨(not_le.1 hn).le, (hr s hs).1.2⟩
      rw [(hr s hs).2] at h1
      exact disjoint_left.1 h.after h1 (h.into _ hG')
  have hsur : ∀ s ∈ Ioo s₀ s₁, ∃ v ∈ Icc (0 : ℝ) 1, g v = u s := fun s hs => g3 _ ⟨(hr s hs).1.1, hle s hs⟩
  choose! σ hσ hσ' using hsur
  have hcσ : ContinuousOn σ (Ioo s₀ s₁) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
    · have h1 : ContinuousAt u s := hu.continuousAt (Ioo_mem_nhds hs.1 hs.2)
      rcases lt_or_ge a 0 with h0 | h0
      · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy using h0.trans_le (hσ y hy).1
      · have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨h0, ha.le.trans (hσ s hs).2⟩
        have h2 : g a < u s := by rw [← hσ' s hs]; exact g1 ha' (hσ s hs) ha
        filter_upwards [Ioo_mem_nhds hs.1 hs.2, h1.eventually_const_lt h2] with y hy hy'
        rw [← hσ' y hy] at hy'
        exact (g1.lt_iff_lt ha' (hσ y hy)).1 hy'
    · have h1 : ContinuousAt u s := hu.continuousAt (Ioo_mem_nhds hs.1 hs.2)
      rcases lt_or_ge 1 a with h0 | h0
      · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy using (hσ y hy).2.trans_lt h0
      · have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨(hσ s hs).1.trans ha.le, h0⟩
        have h2 : u s < g a := by rw [← hσ' s hs]; exact g1 (hσ s hs) ha' ha
        filter_upwards [Ioo_mem_nhds hs.1 hs.2, h1.eventually_lt_const h2] with y hy hy'
        rw [← hσ' y hy] at hy'
        exact (g1.lt_iff_lt (hσ y hy) ha').1 hy'
  refine ⟨σ, hcσ, fun s hs => ⟨hσ s hs, hσ' s hs, ?_⟩⟩
  refine hopen (fun s => A.run (σ s) = G s) (fun s hs hn => ?_) (fun s hs hG' => ?_) s hs
  · have h1 : ContinuousAt (fun y => A.run (σ y)) s :=
      (N17_2Window.continuous_run A).continuousAt.comp (hcσ.continuousAt (Ioo_mem_nhds hs.1 hs.2))
    have h2 : ContinuousAt G s := hG.continuousAt (Ioo_mem_nhds hs.1 hs.2)
    exact (ContinuousAt.ne_iff_eventually_ne h1 h2).1 hn
  · have h1 : f (A.run (σ s)) = f (G s) := by rw [g4 _ (hσ s hs), hσ' s hs, (hr s hs).2]
    refine h.inj ?_ hG' h1
    by_contra hn
    have h2 := h.bank _ (h.shut ⟨_, hσ s hs, rfl⟩) hn
    rw [h1] at h2
    exact disjoint_left.1 h.apart (h.into _ hG') h2

end IGBlueprint.Lib.N78_Mzl
