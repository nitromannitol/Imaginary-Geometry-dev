import IGBlueprint.Lib.N49_5FinCutA

/-!
# Node 49.5: a band from its outer parts

`pre_glue`: if the outer parts `Zo Z c` are bands of `Xo X c` for contacts `c` which tend to the common start of the two banks, and the path
is at this point only at its end, then `Z` is a band of `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {c x y z w p q : Sph} {X a : Curve} {s : Side} {Z : BankPair} {G : Set Chamber} {C : Chamber}

/-- A contact with a band behind it. -/
structure Good (Z : BankPair) (X : Curve) (c : Sph) : Prop where
  mem : c ∈ Z.contacts
  ne0 : c ≠ X.finish
  ne1 : c ≠ X.start
  pre : Pre (Zo Z c) (Zo Z c).disks (Xo X c)
  vis : c ∈ X.trace

/-- Good contacts tend to the start of the banks. -/
structure Cof (Z : BankPair) (X : Curve) : Prop where
  walk : ∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start
  last : X.times X.finish = {1}
  cof : ∀ ε > 0, ∃ c, Good Z X c ∧ (∀ s, (Z s).firstTime {c} < ε) ∧ 1 - ε < X.firstTime {c}

namespace Cof

variable (h : Cof Z X)
include h

theorem seed_mem (s : Side) : X.finish ∈ (Z s).trace := ⟨0, mem0, (h.walk s).2.1⟩

theorem seed_time (s : Side) : (Z s).firstTime {X.finish} = 0 := le_antisymm (first_le mem0 (h.walk s).2.1) (first_mem _ _).1

theorem time_pos (hz : z ∈ (Z s).trace) (h0 : z ≠ X.finish) : 0 < (Z s).firstTime {z} := by
  refine lt_of_le_of_ne (first_mem _ _).1 fun e => h0 ?_
  rw [← first_run hz, ← e]; exact (h.walk s).2.1

theorem time_lt (hz : z ∈ X.trace) (h0 : z ≠ X.finish) : X.firstTime {z} < 1 := by
  refine lt_of_le_of_ne (first_mem _ _).2 fun e => h0 ?_
  rw [← first_run hz, e]; rfl

/-- **The order of the contacts is the same on both sides.** -/
theorem two : Two Z := by
  refine ⟨fun s => (h.walk s).1, ?_⟩
  have key : ∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts, x ≠ X.finish → y ≠ X.finish → ((Z .left).precedes x y ↔ (Z .right).precedes x y) := by
    intro x hx y hy hx0 hy0
    have p1 := h.time_pos hx.1 hx0
    have p2 := h.time_pos hx.2 hx0
    have p3 := h.time_pos hy.1 hy0
    have p4 := h.time_pos hy.2 hy0
    obtain ⟨c, hc, hs, -⟩ := h.cof _ (lt_min (lt_min p1 p2) (lt_min p3 p4))
    have b : ∀ s, (Z s).precedes c x ∧ (Z s).precedes c y := by
      rintro (_ | _)
      · exact ⟨⟨hc.mem.1, hx.1, ((hs _).le.trans (min_le_left _ _)).trans (min_le_left _ _)⟩,
          ⟨hc.mem.1, hy.1, ((hs _).le.trans (min_le_right _ _)).trans (min_le_left _ _)⟩⟩
      · exact ⟨⟨hc.mem.2, hx.2, ((hs _).le.trans (min_le_left _ _)).trans (min_le_right _ _)⟩,
          ⟨hc.mem.2, hy.2, ((hs _).le.trans (min_le_right _ _)).trans (min_le_right _ _)⟩⟩
    have tl := fun s => tail_facts (h.walk s).1 (contact_on s hc.mem) (by rw [(h.walk s).2.2]; exact hc.ne1)
    have m : ∀ {p}, (∀ s, (Z s).precedes c p) → p ∈ (Zo Z c).contacts := fun {p} hp =>
      ⟨by show p ∈ (Zo Z c .left).trace; exact (tl .left).2.2.2.1 ▸ hp .left, by
        show p ∈ (Zo Z c .right).trace; exact (tl .right).2.2.2.1 ▸ hp .right⟩
    rw [← (tl .left).2.2.2.2 x y (b _).1 (b _).2, ← (tl .right).2.2.2.2 x y (b _).1 (b _).2]
    exact hc.pre.order x (m fun s => (b s).1) y (m fun s => (b s).2)
  intro x hx y hy
  by_cases hx0 : x = X.finish
  · subst hx0
    exact ⟨fun _ => ⟨hx.2, hy.2, by rw [h.seed_time]; exact (first_mem _ _).1⟩, fun _ => ⟨hx.1, hy.1, by rw [h.seed_time]; exact (first_mem _ _).1⟩⟩
  by_cases hy0 : y = X.finish
  · subst hy0
    constructor
    · intro h1; have := h1.2.2; rw [h.seed_time] at this; exact absurd this (not_le.2 (h.time_pos hx.1 hx0))
    · intro h1; have := h1.2.2; rw [h.seed_time] at this; exact absurd this (not_le.2 (h.time_pos hx.2 hx0))
  exact key x hx y hy hx0 hy0

theorem hd (hc : Good Z X c) : Hd Z X c := by
  have T := h.two
  have hf : ∀ s, c ≠ (Z s).finish := fun s => by rw [(h.walk s).2.2]; exact hc.ne1
  have ht : X.firstTime {c} ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne (first_mem X c).1 fun e => hc.ne1 ?_, (first_mem X c).2⟩
    rw [← first_run hc.vis, ← e]; rfl
  refine ⟨T, hc.mem, hf, ht, fun s p hp => ?_⟩
  have h1 : p ∈ (Zo Z c s).trace := by rw [(T.tail hc.mem hf s).2.2.2.1]; exact hp
  exact (head_trace ht).1 ((hc.pre.back s).1 h1)

/-- A good contact before a given point of a bank and behind a given time. -/
theorem before (hz : z ∈ (Z s).trace) (h0 : z ≠ X.finish) {t : ℝ} (ht : t < 1) : ∃ c, Good Z X c ∧ (Z s).precedes c z ∧ c ≠ z ∧
    t < X.firstTime {c} := by
  obtain ⟨c, hc, hs, ht'⟩ := h.cof _ (lt_min (h.time_pos hz h0) (sub_pos.2 ht))
  have h1 := (hs s).trans_le (min_le_left _ _)
  refine ⟨c, hc, ⟨contact_on s hc.mem, hz, h1.le⟩, fun e => ?_, ?_⟩
  · rw [e] at h1; exact lt_irrefl _ h1
  · have := min_le_right ((Z s).firstTime {z}) (1 - t); linarith

theorem leave_ne (hC : C ∈ Z.disks) : C.enter ≠ X.finish := fun e => by
  have h1 := (hC.2.2.1 .left).2.2
  rw [e, h.seed_time] at h1
  refine disk_ne hC (h.two.simple .left |> fun _ => ?_)
  rw [e, ← first_run hC.2.1.1, le_antisymm h1 (first_mem _ _).1]; exact (h.walk _).2.1

/-- Each disk lies behind a good contact. -/
theorem disk_c (hC : C ∈ Z.disks) {t : ℝ} (ht : t < 1) : ∃ c, Good Z X c ∧ (∀ s, (Z s).precedes c C.leave) ∧ t < X.firstTime {c} := by
  obtain ⟨c, hc, h1, h2, h3⟩ := h.before (s := .left) hC.1.1 (h.leave_ne hC) ht
  exact ⟨c, hc, (h.two.dich hc.mem hC).resolve_right fun h4 => h2 (prec_eq h1 (h4 .left)), h3⟩

theorem mono {d : Sph} (hc : Good Z X c) (hd' : Good Z X d) (ht : X.firstTime {c} < X.firstTime {d}) (s : Side) : (Z s).precedes d c := by
  rcases prec_total (contact_on s hd'.mem) (contact_on s hc.mem) with h1 | h1
  · exact h1
  · exact absurd ((h.hd hc).sub s d h1).2 (not_le.2 ht)

/-- **A band from its outer parts.** -/
theorem glue : Pre Z Z.disks X := by
  have T := h.two
  have dis : ∀ {c C}, Good Z X c → (C ∈ (Zo Z c).disks ↔ C ∈ Z.disks ∧ ∀ s, (Z s).precedes c C.leave) := fun hc =>
    T.disk_out hc.mem (h.hd hc).fin
  have con : ∀ {c p}, Good Z X c → (p ∈ (Zo Z c).contacts ↔ p ∈ Z.contacts ∧ (Z .left).precedes c p) := fun hc =>
    T.out_contact hc.mem (h.hd hc).fin
  have tl := fun {c} (hc : Good Z X c) => T.tail hc.mem (h.hd hc).fin
  have ac := fun {c C} (hc : Good Z X c) (hC : C ∈ Z.disks) hl s => T.out_across (C := C) hc.mem (h.hd hc).fin hC hl s
  have sX : X.finish ∈ X.trace := ⟨1, mem1, rfl⟩
  have sT : X.firstTime {X.finish} = 1 := by
    have : X.firstTime {X.finish} ∈ X.times X.finish := ⟨first_mem _ _, first_run sX⟩
    rw [h.last] at this; exact this
  have hback : ∀ s, BackwardsOn X (Z s) := by
    intro s
    have hsub : (Z s).trace ⊆ X.trace := fun p hp => by
      by_cases h0 : p = X.finish
      · rw [h0]; exact sX
      · obtain ⟨c, hc, h1, -⟩ := h.before hp h0 zero_lt_one
        exact ((h.hd hc).sub s p h1).1
    refine ⟨hsub, fun x hx y hy => ?_⟩
    by_cases hx0 : x = X.finish
    · subst hx0
      exact ⟨fun _ => ⟨hsub hy, sX, by rw [sT]; exact (first_mem _ _).2⟩, fun _ => ⟨hx, hy, by rw [h.seed_time]; exact (first_mem _ _).1⟩⟩
    by_cases hy0 : y = X.finish
    · subst hy0
      constructor
      · intro h1; have := h1.2.2; rw [h.seed_time] at this; exact absurd this (not_le.2 (h.time_pos hx hx0))
      · intro h1; have := h1.2.2; rw [sT] at this; exact absurd this (not_le.2 (h.time_lt (hsub hx) hx0))
    obtain ⟨c, hc, h1, -, h3⟩ := h.before hx hx0 zero_lt_one
    obtain ⟨d, hd', h1', -, h3'⟩ := h.before hy hy0 (h.time_lt hc.vis hc.ne0)
    have hx' := N57_2Fin.prec_trans (h.mono hc hd' h3' s) h1
    have h4 := (hd'.pre.back s).2 x (by rw [(tl hd' s).2.2.2.1]; exact hx') y (by rw [(tl hd' s).2.2.2.1]; exact h1')
    exact ((h.hd hd').back_iff hx' h1').1 h4
  -- a visit before `c` lies in the disks behind `c`
  have early : ∀ {c B t}, Good Z X c → B ∈ Z.disks → t ∈ B.interval X → t < X.firstTime {c} → ∀ s, (Z s).precedes c B.leave := by
    intro c B t hc hB ht hlt
    refine (T.dich hc.mem hB).resolve_right fun h1 => ?_
    have h2 := (((hback .left).2 _ hB.1.1 _ hc.mem.1).1 (h1 _)).2.2
    exact absurd (h2.trans ht.1) (not_le.2 hlt)
  refine ⟨h.walk, T.order, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, hback, ?_, ?_, ?_, Subset.rfl⟩
  · -- no simple curve in the contacts
    intro a ha hs
    obtain ⟨u, v, hu, hv, huv, hoff⟩ : ∃ u v : ℝ, u ∈ I ∧ v ∈ I ∧ u < v ∧ ∀ t ∈ Icc u v, a.run t ≠ X.finish := by
      by_cases hm : ∃ t ∈ Icc (0 : ℝ) (1/2), a.run t = X.finish
      · obtain ⟨t, ht, e⟩ := hm
        refine ⟨3/4, 1, ⟨by norm_num, by norm_num⟩, mem1, by norm_num, fun r hr h1 => ?_⟩
        have := ha ⟨ht.1, ht.2.trans (by norm_num)⟩ ⟨by linarith [hr.1], hr.2⟩ (e.trans h1.symm)
        linarith [hr.1, ht.2]
      · push Not at hm
        exact ⟨0, 1/2, mem0, ⟨by norm_num, by norm_num⟩, by norm_num, hm⟩
    have hcs : ContinuousOn (fun t => (Z .left).firstTime {a.run t}) (Icc u v) := by
      obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ContinuousOn φ I ∧ ∀ t ∈ I, φ t = (Z .left).firstTime {a.run t} := by
        have hinj := N7_1C.injective_rep (h.walk .left).1
        have hem := (((Z .left).rep.continuous.isClosedEmbedding hinj)).isEmbedding
        have hc : Continuous fun t : I => (⟨(Z .left).firstTime {a.run t}, first_mem _ _⟩ : I) := by
          rw [hem.continuous_iff]
          refine ((N17_2Window.continuous_run a).comp continuous_subtype_val).congr fun t => ?_
          show a.run t = (Z .left).rep _
          rw [← N17_2Chart.run_coe]; exact (first_run (hs (run_mem a t.2)).1).symm
        refine ⟨fun t => (Z .left).firstTime {a.run t}, ?_, fun t _ => rfl⟩
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_subtype_val.comp hc
      exact (hφ.1.congr fun t ht => (hφ.2 t ht).symm).mono (Icc_subset_Icc hu.1 hv.2)
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv.le) hcs
    have hmI : m ∈ I := ⟨hu.1.trans hm.1, hm.2.trans hv.2⟩
    obtain ⟨c, hc, h1, -⟩ := h.before (s := .left) (hs (run_mem a hmI)).1 (hoff m hm) zero_lt_one
    refine hc.pre.thin _ (part_arc ha hu hv huv).simple ?_
    rw [N15_1.trace_part a hu.1 huv.le hv.2]
    rintro _ ⟨t, ht, rfl⟩
    have h2 := hs (run_mem a ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩)
    exact (con hc).2 ⟨h2, hc.mem.1, h2.1, h1.2.2.trans (hmin ht)⟩
  · -- the edges
    rintro s z ⟨hz, hn⟩
    have h0 : z ≠ X.finish := fun e => hn (by rw [e]; exact ⟨h.seed_mem .left, h.seed_mem .right⟩)
    obtain ⟨c, hc, h1, h2, -⟩ := h.before hz h0 zero_lt_one
    obtain ⟨C, ⟨hC, h3⟩, h4⟩ := hc.pre.edge s z ⟨by rw [(tl hc s).2.2.2.1]; exact h1, fun h' => hn ((con hc).1 h').1⟩
    obtain ⟨hC, hl⟩ := (dis hc).1 hC
    refine ⟨C, ⟨hC, by rw [← ac hc hC hl]; exact h3⟩, ?_⟩
    rintro B ⟨hB, h5⟩
    have hl' : ∀ s, (Z s).precedes c B.leave := (T.dich hc.mem hB).resolve_right fun h6 => h2 (prec_eq h1
      (N57_2Fin.prec_trans ((mem_arc (T.simple s) (hB.2.2.1 s)).1 (open_sub _ h5)).2 (h6 s)))
    exact h4 B ⟨(dis hc).2 ⟨hB, hl'⟩, by rw [ac hc hB hl']; exact h5⟩
  · intro C hC B hB hne
    obtain ⟨c, hc, hl, -⟩ := h.disk_c hC zero_lt_one
    obtain ⟨d, hd', hl', h3⟩ := h.disk_c hB (h.time_lt hc.vis hc.ne0)
    exact hd'.pre.apart C ((dis hd').2 ⟨hC, fun s => N57_2Fin.prec_trans (h.mono hc hd' h3 s) (hl s)⟩) B ((dis hd').2 ⟨hB, hl'⟩) hne
  · intro C hC
    obtain ⟨c, hc, hl, -⟩ := h.disk_c hC zero_lt_one
    have h1 := hc.pre.tiled.1 C ((dis hc).2 ⟨hC, hl⟩)
    exact ⟨h1.1, ((h.hd hc).covered hl hC).1 h1.2⟩
  · intro C hC B hB hne
    obtain ⟨c, hc, hl, -⟩ := h.disk_c hC zero_lt_one
    obtain ⟨d, hd', hl', h3⟩ := h.disk_c hB (h.time_lt hc.vis hc.ne0)
    have hl2 := fun s => N57_2Fin.prec_trans (h.mono hc hd' h3 s) (hl s)
    have h1 := hd'.pre.tiled.2.1 C ((dis hd').2 ⟨hC, hl2⟩) B ((dis hd').2 ⟨hB, hl'⟩) hne
    rwa [(h.hd hd').prior hl2 hC hl' hB, (h.hd hd').prior hl' hB hl2 hC] at h1
  · intro r t hr hrt ht
    have hr1 : r < 1 := hrt.trans_le ht
    obtain ⟨c, hc, -, h1⟩ := h.cof (1 - r) (by linarith)
    have h1 : r < X.firstTime {c} := by linarith
    have H := h.hd hc
    set τ := X.firstTime {c}
    obtain ⟨C, hC, v, hv, hv'⟩ := hc.pre.tiled.2.2 (r / τ) (min t τ / τ) (div_nonneg hr H.time.1.le)
      (div_lt_div_of_pos_right (lt_min hrt h1) H.time.1) ((div_le_one H.time.1).2 (min_le_right _ _))
    obtain ⟨hC, hl⟩ := (dis hc).1 hC
    refine ⟨C, hC, τ * v, ⟨?_, ?_⟩, (H.interval hl hC).2.1 hv'⟩
    · have := hv.1; rw [div_lt_iff₀ H.time.1] at this; linarith
    · have := hv.2; rw [lt_div_iff₀ H.time.1] at this; have h2 := min_le_left t τ; linarith
  · intro C hC B hB hne
    obtain ⟨c, hc, hl, -⟩ := h.disk_c hC zero_lt_one
    obtain ⟨d, hd', hl', h3⟩ := h.disk_c hB (h.time_lt hc.vis hc.ne0)
    have hl2 := fun s => N57_2Fin.prec_trans (h.mono hc hd' h3 s) (hl s)
    have h1 := hd'.pre.prior C ((dis hd').2 ⟨hC, hl2⟩) B ((dis hd').2 ⟨hB, hl'⟩) hne
    rw [(h.hd hd').prior hl2 hC hl' hB] at h1
    exact h1.trans ((tl hd' .left).2.2.2.2 _ _ (N57_2Fin.prec_trans (hl' _) (hB.2.2.1 _)) (hl2 _))
  · intro z hz
    by_cases h0 : z = X.finish
    · subst h0; show (X.times _).encard = 1; rw [h.last]; exact encard_singleton _
    have hzX := (hback .left).1 hz.1
    refine encard_eq_one.2 ⟨X.firstTime {z}, Subset.antisymm (fun t ht => ?_) ?_⟩
    · have ht1 : t < 1 := lt_of_le_of_ne ht.1.2 fun e => h0 (by rw [← ht.2, e]; rfl)
      obtain ⟨c, hc, h1, -, h3⟩ := h.before hz.1 h0 ht1
      have H := h.hd hc
      obtain ⟨v, hv⟩ := encard_eq_one.1 (hc.pre.once z ((con hc).2 ⟨hz, h1⟩))
      have key : ∀ r ∈ X.times z, r ≤ X.firstTime {c} → r / X.firstTime {c} = v := fun r hr hr' => by
        have : r / X.firstTime {c} ∈ (Xo X c).times z := (head_times H.time).2 ⟨div_mem H.time hr.1.1 hr', by
          rw [mul_div_cancel₀ _ H.time.1.ne']; exact hr⟩
        rw [hv] at this; exact this
      have e1 := key t ht h3.le
      have e2 := key _ ⟨first_mem X z, first_run hzX⟩ (H.sub _ _ h1).2
      exact (div_left_inj' H.time.1.ne').1 (e1.trans e2.symm)
    · rintro _ rfl; exact ⟨first_mem _ _, first_run hzX⟩
  · rintro z ⟨hz, hn⟩
    have h0 : z ≠ X.finish := fun e => hn (by rw [e]; exact ⟨h.seed_mem .left, h.seed_mem .right⟩)
    have at_c : ∀ t ∈ X.times z, ∃ c, Good Z X c ∧ t < X.firstTime {c} ∧ X.firstTime {z} < X.firstTime {c} := fun t ht => by
      have ht1 : t < 1 := lt_of_le_of_ne ht.1.2 fun e => h0 (by rw [← ht.2, e]; rfl)
      obtain ⟨c, hc, -, h1⟩ := h.cof (1 - max t (X.firstTime {z})) (by
        have := max_lt ht1 (h.time_lt hz h0); linarith)
      have h1 : max t (X.firstTime {z}) < X.firstTime {c} := by linarith
      exact ⟨c, hc, (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1⟩
    have get : ∀ {c}, Good Z X c → X.firstTime {z} < X.firstTime {c} → ∃! C ∈ (Zo Z c).disks, z ∈ closure C.U ∧
        (Xo X c).times z ⊆ C.interval (Xo X c) := fun {c} hc hlt =>
      hc.pre.inside z ⟨(head_trace (h.hd hc).time).2 ⟨hz, hlt.le⟩, fun h' => hn ((con hc).1 h').1⟩
    have ff : X.firstTime {z} ∈ X.times z := ⟨first_mem _ _, first_run hz⟩
    have tr : ∀ {c B} (hc : Good Z X c), B ∈ Z.disks → (∀ s, (Z s).precedes c B.leave) → (Xo X c).times z ⊆ B.interval (Xo X c) →
        ∀ t ∈ X.times z, t < X.firstTime {c} → t ∈ B.interval X := fun {c B} hc hB hl hs t ht hlt => by
      have H := h.hd hc
      have h2 := hs ((head_times H.time).2 ⟨div_mem H.time ht.1.1 hlt.le, by rw [mul_div_cancel₀ _ H.time.1.ne']; exact ht⟩)
      have h3 := (H.interval hl hB).1.1 h2
      rwa [mul_div_cancel₀ _ H.time.1.ne'] at h3
    obtain ⟨c, hc, -, h2⟩ := at_c _ ff
    obtain ⟨C, ⟨hC, h3, h4⟩, h5⟩ := get hc h2
    obtain ⟨hC, hl⟩ := (dis hc).1 hC
    have back : ∀ {B}, B ∈ Z.disks → (∀ s, (Z s).precedes c B.leave) → z ∈ closure B.U → (∀ t ∈ X.times z, t < X.firstTime {c} →
        t ∈ B.interval X) → B = C := fun {B} hB hl' h6 h7 => h5 B ⟨(dis hc).2 ⟨hB, hl'⟩, h6, fun v hv => by
      have H := h.hd hc
      have h8 := (head_times H.time).1 hv
      refine (H.interval hl' hB).1.2 (h7 _ h8.2 (lt_of_le_of_ne (mul_le_of_le_one_right H.time.1.le h8.1.2) fun e => hn ?_))
      rw [← h8.2.2, e, first_run hc.vis]; exact hc.mem⟩
    refine ⟨C, ⟨hC, h3, fun t ht => ?_⟩, ?_⟩
    · obtain ⟨d, hd', h6, h7⟩ := at_c t ht
      obtain ⟨D, ⟨hD, h8, h9⟩, -⟩ := get hd' h7
      obtain ⟨hD, hlD⟩ := (dis hd').1 hD
      have h10 := tr hd' hD hlD h9
      have h11 : D = C := by
        by_cases hcd : X.firstTime {c} ≤ X.firstTime {d}
        · exact back hD (early hc hD (h10 _ ff h7) h2) h8 fun r hr hrc => h10 r hr (hrc.trans_le hcd)
        · -- `d` is behind `c`
          obtain ⟨B, ⟨-, -, -⟩, h12⟩ := get hd' h7
          have hlC : ∀ s, (Z s).precedes d C.leave := early hd' hC (tr hc hC hl h4 _ ff h2) h7
          have e1 : C = B := h12 C ⟨(dis hd').2 ⟨hC, hlC⟩, h3, fun v hv => by
            have H := h.hd hd'
            have h13 := (head_times H.time).1 hv
            refine (H.interval hlC hC).1.2 (tr hc hC hl h4 _ h13.2 (lt_of_le_of_lt (mul_le_of_le_one_right H.time.1.le h13.1.2) (not_le.1 hcd)))⟩
          have e2 : D = B := h12 D ⟨(dis hd').2 ⟨hD, hlD⟩, h8, h9⟩
          exact e2.trans e1.symm
      rw [← h11]; exact h10 t ht h6
    · rintro B ⟨hB, h6, h7⟩
      exact back hB (early hc hB (h7 ff) h2) h6 fun t ht _ => h7 ht

end Cof

end IGBlueprint.Lib.N49_5Fin
