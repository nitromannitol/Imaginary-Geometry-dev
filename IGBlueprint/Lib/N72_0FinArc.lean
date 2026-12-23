import IGBlueprint.Lib.N72_0FinCar

/-!
# Node 72.0: arcs with one start

`arc_back`: if a simple curve `c` runs, near its start, in the image of an arc `G` with the same start, then near the start the image of `G` is in `c`.
`carry`: near the target the banks of a path are the images of the banks of the path after the time `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Car

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 Whole pre_of_ordered rim_trace)
open IGBlueprint.Lib.N57_2Fin (Later Is Ph wp lc liftC liftF_cont liftF_mem Ph_cont Ph_inj Ph_ne half_free rim_of lc_cont wp_cont wp_ne lift_end Kap exists_kap)
open IGBlueprint.Lib.N23_1Fin (AllGen)

local notation "I" => unitInterval

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

/-- **Two arcs with one start.** -/
theorem arc_back {c : Curve} (hc : c.Simple) {G : ℝ → Sph} (hG : ContinuousOn G I) {p : Sph} (h0 : c.start = p) (hp : ∀ t ∈ Ioc (0:ℝ) 1, G t ≠ p)
    {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) (hi : InjOn G (Icc 0 δ)) {N : Set Sph} (hN : N ∈ 𝓝 p) (hs : c.trace ∩ N ⊆ G '' I) :
    ∃ N' ∈ 𝓝 p, G '' I ∩ N' ⊆ c.trace := by
  have hfar : ∀ {a : ℝ}, 0 < a → (G '' Icc a 1)ᶜ ∈ 𝓝 p := fun {a} ha => by
    refine ((isCompact_Icc.image_of_continuousOn (hG.mono (Icc_subset_Icc_left ha.le))).isClosed.isOpen_compl).mem_nhds ?_
    rintro ⟨t, ht, e⟩; exact hp t ⟨ha.trans_le ht.1, ht.2⟩ e
  have h1 : c.run ⁻¹' (N ∩ (G '' Icc δ 1)ᶜ) ∈ 𝓝 (0:ℝ) :=
    (run_cont c).continuousAt.preimage_mem_nhds (by rw [show c.run 0 = p from h0]; exact inter_mem hN (hfar hδ.1))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  set e := min (ε/2) 1 with he
  have he0 : 0 < e := lt_min (by linarith) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hsub : ∀ t ∈ Icc (0:ℝ) e, ∃ u ∈ Icc (0:ℝ) δ, G u = c.run t := fun t ht => by
    have h2 := hb (show t ∈ ball (0:ℝ) ε by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (ε/2) 1])
    obtain ⟨u, hu, e2⟩ := hs ⟨run_mem c ⟨ht.1, ht.2.trans he1⟩, h2.1⟩
    refine ⟨u, ⟨hu.1, not_lt.1 fun h => h2.2 ⟨u, ⟨h.le, hu.2⟩, e2⟩⟩, e2⟩
  choose! β hβ hβ' using hsub
  have hcβ : ContinuousOn β (Icc 0 e) := by
    let κ : Icc (0 : ℝ) δ → Sph := fun t => G t
    have k1 : Continuous κ := (hG.mono (Icc_subset_Icc_right hδ.2)).restrict
    have k2 : Function.Injective κ := fun x y h => Subtype.ext (hi x.2 y.2 h)
    have k3 := (k1.isClosedEmbedding k2).isEmbedding
    rw [continuousOn_iff_continuous_restrict]
    let β' : Icc (0:ℝ) e → Icc (0:ℝ) δ := fun t => ⟨β t, hβ t t.2⟩
    have k4 : Continuous β' := k3.continuous_iff.2 (((run_cont c).comp continuous_subtype_val).congr fun t => (hβ' t t.2).symm)
    exact continuous_subtype_val.comp k4
  have hz : ∀ t ∈ Icc (0:ℝ) e, G (β t) = p → t = 0 := fun t ht h => by
    rw [hβ' t ht, ← h0] at h
    exact hc ⟨ht.1, ht.2.trans he1⟩ ⟨le_rfl, zero_le_one⟩ h
  have hb0 : β 0 = 0 := by
    by_contra hn
    have h2 := hβ 0 ⟨le_rfl, he0.le⟩
    exact hp (β 0) ⟨lt_of_le_of_ne h2.1 (Ne.symm hn), h2.2.trans hδ.2⟩ ((hβ' 0 ⟨le_rfl, he0.le⟩).trans h0)
  have hee : e ∈ Icc (0:ℝ) e := ⟨he0.le, le_rfl⟩
  have hbe : 0 < β e := lt_of_le_of_ne (hβ e hee).1 fun h => by
    have h2 := hβ' e hee
    rw [← h, ← hb0, hβ' 0 ⟨le_rfl, he0.le⟩] at h2
    exact he0.ne (hc ⟨le_rfl, zero_le_one⟩ ⟨he0.le, he1⟩ h2)
  refine ⟨_, hfar hbe, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
  have ht' : t ∈ Icc (β 0) (β e) := ⟨by rw [hb0]; exact ht.1, not_lt.1 fun h => hn ⟨t, ⟨h.le, ht.2⟩, rfl⟩⟩
  obtain ⟨u, hu, e2⟩ := intermediate_value_Icc he0.le hcβ ht'
  rw [← e2, hβ' u hu]; exact run_mem c ⟨hu.1, hu.2.trans he1⟩

section Path

variable {r r' : Radial} {T : ℝ≥0} {Z Z' : BankPair}

/-- Near the target the lift is late, in the open half-plane. -/
theorem near_late (hw : Whole r) (hA : AllGen r.W) (t₀ : ℝ≥0) : ∃ N ∈ 𝓝 (pt 0), ∀ x ∈ (liftC r).trace ∩ N, x ≠ pt 0 →
    x ∈ half ∧ ∃ t, t₀ < t ∧ x = wp (lc r t) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  obtain ⟨t₁, -, h1⟩ := N51_4Fin.late hw hA 0
  have hcl : IsClosed ((fun t => wp (lc r t)) '' Icc 0 (max t₀ t₁)) := (isCompact_Icc.image (wp_cont.comp (lc_cont hA))).isClosed
  refine ⟨_, hcl.isOpen_compl.mem_nhds (by rintro ⟨t, -, e⟩; exact wp_ne _ e), ?_⟩
  rintro x ⟨⟨u, hu, rfl⟩, hx⟩ hx0
  have hu1 : u < 1 := hu.2.lt_of_ne fun e => hx0 (by rw [e]; exact lift_end hA hw)
  obtain ⟨t, rfl⟩ := k.surj u ⟨hu.1, hu1⟩
  rw [k.run] at hx ⊢
  have ht : max t₀ t₁ < t := not_le.1 fun h => hx ⟨t, ⟨bot_le, h⟩, rfl⟩
  refine ⟨N51_4Fin.late_half hA ?_, t, (le_max_left _ _).trans_lt ht, rfl⟩
  have := (h1 t ((le_max_right _ _).trans ht.le)).1
  rwa [zero_add] at this

/-- **Near the target the banks are the images of the later banks.** -/
theorem carry (hw : Whole r) (hA : AllGen r.W) (S : Aft r T r' Z') (hZ : Is Z (liftC r)) :
    ∃ N ∈ 𝓝 (pt 0), ∀ s, (Z s).trace ∩ N = Ph r.W T '' (Z' s).trace ∩ N := by
  have key : ∀ s, ∃ N ∈ 𝓝 (pt 0), (Z s).trace ∩ N = Ph r.W T '' (Z' s).trace ∩ N := fun s => by
    have hP := pre_of_ordered hZ.ord
    have hP' := pre_of_ordered S.is.ord
    have hcl : IsClosed ((fun t => wp (lc r t)) '' Icc 0 T) := (isCompact_Icc.image (wp_cont.comp (lc_cont hA))).isClosed
    have hN : ((fun t => wp (lc r t)) '' Icc 0 T)ᶜ ∈ 𝓝 (pt 0) := hcl.isOpen_compl.mem_nhds (by rintro ⟨t, -, e⟩; exact wp_ne _ e)
    have hsub : (Z s).trace ∩ ((fun t => wp (lc r t)) '' Icc 0 T)ᶜ ⊆ Ph r.W T '' (Z' s).trace := fun x hx => bank_later hw hA S hZ s hx.1 hx.2
    have hst : (Z s).start = pt 0 := (hZ.ord.1 s).2.1.trans (lift_end hA hw)
    have hst' : (Z' s).start = pt 0 := (S.is.ord.1 s).2.1.trans (lift_end S.gen S.whole)
    have hi' := (S.is.ord.1 s).1
    have hsub' : (Z' s).trace ⊆ (liftC r').trace := (hP'.back s).1
    have hhalf := lift_half S.whole S.gen
    have him : Ph r.W T '' (Z' s).trace = (fun t => Ph r.W T ((Z' s).run t)) '' I := by
      unfold Curve.trace; rw [image_image]
    have hG : ContinuousOn (fun t => Ph r.W T ((Z' s).run t)) I :=
      ((Ph_cont hA).mono (hsub'.trans hhalf)).comp (run_cont _).continuousOn fun t ht => run_mem _ ht
    obtain ⟨N₁, h1, h2⟩ := near_late S.whole S.gen 0
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((run_cont (Z' s)).continuousAt.preimage_mem_nhds (x := 0) (by
      rw [show (Z' s).run 0 = pt 0 from hst']; exact h1))
    have hd : min (ε/2) 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
    have hne : ∀ t ∈ Ioc (0:ℝ) 1, (Z' s).run t ≠ pt 0 := fun t ht e => ht.1.ne' (hi' ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans hst'.symm))
    have hinj : InjOn (fun t => Ph r.W T ((Z' s).run t)) (Icc 0 (min (ε/2) 1)) := by
      intro a ha b hb' e
      have hda : ∀ a ∈ Icc (0:ℝ) (min (ε/2) 1), a ∈ I ∧ a ∈ ball (0:ℝ) ε := fun a ha => ⟨⟨ha.1, ha.2.trans hd.2⟩, by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1]; linarith [ha.2, min_le_left (ε/2) 1]⟩
      obtain ⟨i1, i2⟩ := hda a ha
      obtain ⟨i3, i4⟩ := hda b hb'
      refine hi' i1 i3 (Ph_inj hA (hhalf (hsub' (run_mem _ i1))) (hhalf (hsub' (run_mem _ i3))) e fun h0 => ?_)
      exact half_free hA (h2 _ ⟨hsub' (run_mem _ i1), hb i2⟩ h0).1
    obtain ⟨N', h3, h4⟩ := arc_back (hZ.ord.1 s).1 hG hst (fun t ht e => hne t ht (Ph_ne.1 e)) hd hinj hN (him ▸ hsub)
    refine ⟨_, inter_mem hN h3, ?_⟩
    ext x
    exact ⟨fun h => ⟨hsub ⟨h.1, h.2.1⟩, h.2⟩, fun h => ⟨h4 ⟨him ▸ h.1, h.2.2⟩, h.2⟩⟩
  choose N hN hN' using key
  refine ⟨N .left ∩ N .right, inter_mem (hN _) (hN _), fun s => ?_⟩
  cases s
  · rw [← inter_assoc, hN', inter_assoc]
  · rw [inter_comm (N _), ← inter_assoc, hN', inter_assoc]

end Path

end IGBlueprint.Lib.N72_0Fin.Car
