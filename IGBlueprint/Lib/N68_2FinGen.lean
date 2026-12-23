import IGBlueprint.Lib.N68_2FinJmp
import IGBlueprint.Lib.HarmRemovable
import IGBlueprint.Lib.N28_4FinBase
import IGBlueprint.Lib.N31_8FinJump

/-!
# Node 68.2: a generic point of the frontier of a component

`Room γ τ u D`: `D` is a component of the half-plane off the two arms `γ s '' [0, τ s]`. Its frontier has a point `z` in the half-plane off `u` such that each piece
of a bank through `z` contains the frontier near `z` (`exists_generic`, Baire). Near such a point the frontier is an arc of a bank, and `D` is on one side at least
(`exists_disc`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc Co Fol neg)
open IGBlueprint.Lib.N28_4Fin (pass exists_flat)

theorem isOpen_H : IsOpen H := QuantumZipper.isOpen_H

theorem convex_half' : Convex ℝ H := convex_halfSpace_im_gt 0

theorem conn_sub {A D : Set ℂ} (hA : IsPreconnected A) (h : (A ∩ D).Nonempty) (hD : IsOpen D) (hd : Disjoint A (frontier D)) : A ⊆ D := by
  have h1 : A ⊆ D ∪ (closure D)ᶜ := fun x hx => by
    by_cases h2 : x ∈ D
    · exact Or.inl h2
    · refine Or.inr fun h3 => disjoint_left.1 hd hx ⟨h3, by rwa [hD.interior_eq]⟩
  exact hA.subset_left_of_subset_union hD isClosed_closure.isOpen_compl (disjoint_left.2 fun x h2 h3 => h3 (subset_closure h2)) h1 h

/-- What is used of the two banks in the plane. -/
structure Two (γ : Side → ℝ → ℂ) (u : ℂ) : Prop where
  mem : u ∈ H
  cont : ∀ s, ContinuousOn (γ s) (Icc 0 1)
  zero : ∀ s, γ s 0 = u
  one : ∀ s, γ s 1 ∉ H
  arcs : Arcs γ

/-- What is used of a component. -/
structure Room (γ : Side → ℝ → ℂ) (τ : Side → ℝ) (u : ℂ) (D : Set ℂ) : Prop where
  time : ∀ s, τ s ∈ Ioo (0 : ℝ) 1
  real : ∀ s, γ s (τ s) ∉ H
  opn : IsOpen D
  ne : D.Nonempty
  sub : D ⊆ H
  off : ∀ s, ∀ t ∈ Icc 0 (τ s), γ s t ∉ D
  bd : ∀ z ∈ frontier D, z ∈ H → ∃ s, ∃ t ∈ Icc 0 (τ s), γ s t = z

/-- The part of the frontier in the half-plane, without the start. -/
def Bd (u : ℂ) (D : Set ℂ) : Set ℂ := frontier D ∩ (H \ {u})

variable {γ : Side → ℝ → ℂ} {τ : Side → ℝ} {u : ℂ} {D : Set ℂ}

theorem Two.ne_end (h : Two γ u) {s : Side} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hH : γ s t ∈ H) (hu : γ s t ≠ u) : t ∈ Ioo (0 : ℝ) 1 :=
  ⟨ht.1.lt_of_ne fun e => hu (by rw [← e, h.zero]), ht.2.lt_of_ne fun e => h.one s (by rwa [e] at hH)⟩

/-- The visit of a frontier point by an arm. -/
theorem Room.visit (h : Two γ u) (r : Room γ τ u D) {z : ℂ} (hz : z ∈ Bd u D) : ∃ s, ∃ t ∈ Ioo 0 (τ s), γ s t = z := by
  obtain ⟨s, t, ht, e⟩ := r.bd z hz.1 hz.2.1
  have h1 := h.ne_end ⟨ht.1, ht.2.trans (r.time s).2.le⟩ (e ▸ hz.2.1) (e ▸ hz.2.2)
  exact ⟨s, t, ⟨h1.1, ht.2.lt_of_ne fun e' => r.real s (by rw [← e', e]; exact hz.2.1)⟩, e⟩

theorem Room.bd_ne (h : Two γ u) (r : Room γ τ u D) : (Bd u D).Nonempty := by
  by_contra hn
  have hd : ∀ z ∈ H, z ≠ u → z ∉ frontier D := fun z h1 h2 h3 => hn ⟨z, h3, h1, h2⟩
  -- the component contains the half-plane without the start
  have key : H \ {u} ⊆ D := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_H u h.mem
    have hball : IsPreconnected (ball u ε \ {u}) := HarmRemovable.isPreconnected_ball_diff
    have hbd : Disjoint (ball u ε \ {u}) (frontier D) := disjoint_left.2 fun z h1 => hd z (hb h1.1) h1.2
    by_cases hu : u ∈ closure D
    · have h1 : (ball u ε \ {u} ∩ D).Nonempty := by
        obtain ⟨z, h1, h2⟩ := mem_closure_iff.1 hu _ isOpen_ball (mem_ball_self hε)
        by_cases e : z = u
        · subst e
          obtain ⟨δ, hδ, hD⟩ := Metric.isOpen_iff.1 r.opn z h2
          have hm : 0 < min ε δ := lt_min hε hδ
          have hd' : dist (z + ((min ε δ / 2 : ℝ) : ℂ)) z = min ε δ / 2 := by
            rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          refine ⟨z + ((min ε δ / 2 : ℝ) : ℂ), ⟨?_, fun e => ?_⟩, hD ?_⟩
          · rw [mem_ball, hd']; linarith [min_le_left ε δ]
          · rw [mem_singleton_iff.1 e, dist_self] at hd'; linarith
          · rw [mem_ball, hd']; linarith [min_le_right ε δ]
        · exact ⟨z, ⟨h1, e⟩, h2⟩
      have h2 := conn_sub hball h1 r.opn hbd
      have hDu : IsOpen (D ∪ {u}) := by
        have : D ∪ {u} = D ∪ ball u ε := by
          ext z; constructor
          · rintro (h3 | rfl); exacts [Or.inl h3, Or.inr (mem_ball_self hε)]
          · rintro (h3 | h3)
            · exact Or.inl h3
            · by_cases e : z = u
              · exact Or.inr e
              · exact Or.inl (h2 ⟨h3, e⟩)
        rw [this]; exact r.opn.union isOpen_ball
      have h3 : H ⊆ D ∪ {u} := by
        refine conn_sub convex_half'.isPreconnected ⟨u, h.mem, Or.inr rfl⟩ hDu (disjoint_left.2 fun z h1 h2 => ?_)
        rw [hDu.frontier_eq, closure_union, closure_singleton] at h2
        have hzu : z ≠ u := fun e => h2.2 (Or.inr e)
        rcases h2.1 with h4 | h4
        · exact hd z h1 hzu ⟨h4, fun h5 => h2.2 (Or.inl (interior_subset h5))⟩
        · exact hzu h4
      exact fun z hz => (h3 hz.1).resolve_right hz.2
    · obtain ⟨z, hz⟩ := r.ne
      have h3 : H ⊆ D := conn_sub convex_half'.isPreconnected ⟨z, r.sub hz, hz⟩ r.opn
        (disjoint_left.2 fun z h1 h2 => if e : z = u then hu (e ▸ h2.1) else hd z h1 e h2)
      exact sdiff_subset.trans h3
  -- the arm leaves the start in the half-plane
  have hτ := r.time .left
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), γ .left t ∈ H :=
    (h.cont .left 0 ⟨le_rfl, zero_le_one⟩).eventually (isOpen_H.mem_nhds (by rw [h.zero]; exact h.mem))
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t := min (ε / 2) (τ .left) / 2 with ht
  have hm : 0 < min (ε / 2) (τ .left) := lt_min (half_pos hε) hτ.1
  have k1 := min_le_left (ε / 2) (τ .left)
  have k2 := min_le_right (ε / 2) (τ .left)
  have hin : ∀ r' ∈ Ioo 0 (2 * t), γ .left r' ∈ H ∧ r' ∈ Icc 0 (τ .left) := fun r' hr => by
    have k3 : 2 * t = min (ε / 2) (τ .left) := by rw [ht]; ring
    rw [k3] at hr
    refine ⟨h1 ⟨?_, hr.1.le, by linarith [hr.2, hτ.2]⟩, hr.1.le, by linarith [hr.2]⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2]
  have hall : ∀ r' ∈ Ioo 0 (2 * t), γ .left r' = u := fun r' hr => by
    by_contra e
    exact r.off .left r' (hin r' hr).2 (key ⟨(hin r' hr).1, e⟩)
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨d, hd0, -, hi⟩ := h.arcs.loc .left t ⟨ht0, by linarith [hτ.2]⟩ (hin t ⟨ht0, by linarith⟩).1
  have k4 : 0 < min d t := lt_min hd0 ht0
  have k5 := min_le_left d t
  have k6 := min_le_right d t
  have m1 : t ∈ Icc (t - d) (t + d) := ⟨by linarith, by linarith⟩
  have m2 : t + min d t / 2 ∈ Icc (t - d) (t + d) := ⟨by linarith, by linarith⟩
  have := hi m1 m2 (by rw [hall t ⟨ht0, by linarith⟩, hall (t + min d t / 2) ⟨by linarith, by linarith⟩])
  linarith

/-- **A generic point of the frontier.** -/
theorem exists_generic (h : Two γ u) (r : Room γ τ u D) : ∃ z ∈ Bd u D, ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, γ s t = z → ∀ O ∈ 𝓝 t,
    ∃ p q : ℝ, t ∈ Icc p q ∧ Icc p q ⊆ O ∩ Ioo 0 1 ∧ ContinuousOn (γ s) (Icc p q) ∧ InjOn (γ s) (Icc p q) ∧ ∃ W ∈ 𝓝 z, Bd u D ∩ W ⊆ γ s '' Icc p q := by
  classical
  have : LocallyCompactSpace (Bd u D) :=
    (isClosed_frontier.isLocallyClosed.inter (isOpen_H.sdiff isClosed_singleton).isLocallyClosed).locallyCompactSpace
  have hn : Nonempty (Bd u D) := (r.bd_ne h).to_subtype
  let P : Side × ℚ × ℚ → Set ℂ := fun i => if Icc (i.2.1 : ℝ) i.2.2 ⊆ Icc 0 1 then γ i.1 '' Icc (i.2.1 : ℝ) i.2.2 else ∅
  have hP : ∀ i, IsClosed (P i) := fun i => by
    show IsClosed (if _ then _ else _)
    split_ifs with h1
    · exact (isCompact_Icc.image_of_continuousOn ((h.cont i.1).mono h1)).isClosed
    · exact isClosed_empty
  let f : Side × ℚ × ℚ → Set (Bd u D) := fun i => Subtype.val ⁻¹' P i
  have hf : ∀ i, IsClosed (f i) := fun i => (hP i).preimage continuous_subtype_val
  have hd : Dense (⋂ i, (frontier (f i))ᶜ) := dense_iInter_of_isOpen (fun i => isClosed_frontier.isOpen_compl) fun i =>
    interior_eq_empty_iff_dense_compl.1 (interior_frontier (hf i))
  obtain ⟨z, hz⟩ := hd.nonempty
  refine ⟨z, z.2, fun s t ht e O hO => ?_⟩
  obtain ⟨d, hd0, hc, hi⟩ := h.arcs.loc s t ht (e ▸ z.2.2.1)
  have hN : O ∩ Ioo 0 1 ∩ Ioo (t - d) (t + d) ∈ 𝓝 t :=
    inter_mem (inter_mem hO (Ioo_mem_nhds ht.1 ht.2)) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have hs : Icc (p : ℝ) q ⊆ O ∩ Ioo 0 1 ∩ Ioo (t - d) (t + d) := fun x hx => hsub (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hs1 : Icc (p : ℝ) q ⊆ Icc (t - d) (t + d) := fun x hx => Ioo_subset_Icc_self (hs hx).2
  have hPe : P (s, p, q) = γ s '' Icc (p : ℝ) q := ite_eq_left fun x hx => Ioo_subset_Icc_self (hs hx).1.2
  refine ⟨p, q, ⟨hp2.le, hq1.le⟩, fun x hx => (hs hx).1, hc.mono hs1, hi.mono hs1, ?_⟩
  have hzf : z ∈ f (s, p, q) := by
    show (z : ℂ) ∈ P (s, p, q)
    rw [hPe]; exact ⟨t, ⟨hp2.le, hq1.le⟩, e⟩
  have hzi : z ∈ interior (f (s, p, q)) := by
    by_contra h1
    exact mem_iInter.1 hz (s, p, q) ⟨subset_closure hzf, h1⟩
  obtain ⟨W, hW, hWs⟩ := mem_nhds_subtype _ _ _ |>.1 (mem_interior_iff_mem_nhds.1 hzi)
  refine ⟨W, hW, fun v hv => ?_⟩
  have := hWs (show (⟨v, hv.1⟩ : Bd u D) ∈ Subtype.val ⁻¹' W from hv.2)
  rwa [← hPe]

end IGBlueprint.Lib.N68_2Fin
