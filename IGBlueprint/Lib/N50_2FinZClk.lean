import IGBlueprint.Lib.N50_2FinRlp

/-!
# Node 50.2, step `LastStep`: levels without a chain

`Lvl c α`: a clock `α` for the component of the origin: it is constant exactly where the component of the origin in the complement of the past is constant.
`lvl_iff`, `not_shut`, `path_clk`: the lemmas of node 48.4 for such a clock, in place of the chain of the contour. The proofs are those of 48.4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin IGBlueprint.Lib.N48_4Fin IGBlueprint.Lib.N48_4Fin.Blk

local notation "I" => unitInterval

/-- **A clock for the component of the origin.** -/
structure Lvl (c : Contour) (α : ℝ → ℝ) : Prop where
  area : c.atArea
  mark : ∀ t, c.η t = 0 ↔ t = c.through 0
  cont : ContinuousOn α (Iio (c.through 0))
  mono : MonotoneOn α (Iio (c.through 0))
  onto : ∀ s, ∃ t < c.through 0, α t = s
  same : ∀ {t s : ℝ}, t < c.through 0 → s < c.through 0 → (α t = α s ↔ rm c 0 t = rm c 0 s)

/-- The clock is not constant around the time `t`. -/
def Inc (c : Contour) (α : ℝ → ℝ) (t : ℝ) : Prop := t < c.through 0 ∧ ¬∃ u v, u < t ∧ t < v ∧ v < c.through 0 ∧ α u = α v

variable {c : Contour} {f : SphereMap} {C : Set ℂ} {a b : Curve} {θ : I → ℝ} {Q : ℝ → ℝ} {α : ℝ → ℝ}

theorem Lvl.first (H : Lvl c α) : Blk.First c := ⟨(H.mark _).2 rfl, fun t ht h => ht.ne ((H.mark t).1 h)⟩

/-- The clock in the open block. -/
theorem lvl_iff_lt (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lvl c α) (hu : Conv c) {s t : I}
    (hst : s ≤ t) (ht : (t:ℝ) < 1) : α (θ s) = α (θ t) ↔ Q s = Q t := by
  have hs : (s:ℝ) < 1 := lt_of_le_of_lt hst ht
  have h0 := H.first
  have hS := fun {p : Sph} (hp : p ∈ half) => B.surv K D H.area h0 hu hs hp
  have hT := fun {p : Sph} (hp : p ∈ half) => B.surv K D H.area h0 hu ht hp
  have cs := exists_cell (isClosed_past a s) pole_mem (K.prj.not_mem hs)
  have ct := exists_cell (isClosed_past a t) pole_mem (K.prj.not_mem ht)
  rw [H.same (B.lt s) (B.lt t), K.prj.inj s s.2 t t.2]
  constructor
  · intro h
    ext p
    constructor
    · intro hp
      have hh := (cs.sub hp).1
      exact (hT hh).1 (h ▸ (hS hh).2 hp)
    · intro hp
      have hh := (ct.sub hp).1
      exact (hS hh).1 (h ▸ (hT hh).2 hp)
  · intro h
    by_contra hne
    have hlt : s < t := lt_of_le_of_ne hst fun h' => hne (h' ▸ rfl)
    obtain ⟨r, r1, r2, r3⟩ := rm_enter (B.mono hlt) (fun ⟨x, hx, ex⟩ => h0.2 x (lt_of_le_of_lt hx (B.lt t)) ex) (Ne.symm hne)
    have hpre : c.η ⁻¹' rm c 0 (θ s) ∈ 𝓝 r := H.area.1.1.continuousAt.preimage_mem_nhds ((rm_open H.area 0 (θ s)).mem_nhds r3)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hpre
    have hran : Icc (θ s) (θ t) ⊆ range θ := by
      have := isPreconnected_univ.image θ B.cont.continuousOn
      rw [image_univ] at this
      exact this.ordConnected.out ⟨s, rfl⟩ ⟨t, rfl⟩
    obtain ⟨ρ, ρ1, ρ2⟩ := exists_between (max_lt r1 (show r - ε < r by linarith))
    have ρ3 := (le_max_left _ _).trans_lt ρ1
    have ρ4 := (le_max_right _ _).trans_lt ρ1
    obtain ⟨x, rfl⟩ := hran ⟨ρ3.le, ρ2.le.trans r2⟩
    obtain ⟨y, rfl⟩ := hran ⟨r1.le, r2⟩
    obtain ⟨w, w1, w2, w3⟩ := B.dense x y (B.mono.lt_iff_lt.1 ρ2)
    have w4 : c.η (θ w) ∈ rm c 0 (θ s) := hb (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [B.mono w1, B.mono w2])
    have w5 : value (f (a.run w)) = c.η (θ w) := by rw [B.eq]; rfl
    have w6 := (hS w3).1 (w5 ▸ w4)
    rw [h] at w6
    exact (ct.sub w6).2 ⟨w, ⟨w.2.1, w2.le.trans (B.mono.le_iff_le.1 r2)⟩, rfl⟩

/-- **The clock in a block.** -/
theorem lvl_iff (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lvl c α) (hu : Conv c) (s t : I) :
    α (θ s) = α (θ t) ↔ Q s = Q t := by
  have hlt1 : ∀ s : I, (s:ℝ) < 1 → α (θ s) < α (θ 1) := fun s hs => by
    have h1 := Blk.to_one K s.2 hs
    have hs' : Q s < Q 1 := by rw [Q_one K.prj]; exact h1
    obtain ⟨m, m1, m2⟩ := exists_between hs'
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hs.le (K.prj.contQ.mono (Icc_subset_Icc_left s.2.1)) ⟨m1.le, m2.le⟩
    have hrI : r ∈ I := ⟨s.2.1.trans hr.1, hr.2⟩
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => m2.ne (h ▸ rfl)
    have h2 : α (θ s) ≤ α (θ ⟨r, hrI⟩) := H.mono (B.lt _) (B.lt _) (B.mono.monotone hr.1)
    have h3 : α (θ s) ≠ α (θ ⟨r, hrI⟩) := fun h => m1.ne ((lvl_iff_lt B K D H hu (show s ≤ ⟨r, hrI⟩ from hr.1) hr1).1 h)
    exact (lt_of_le_of_ne h2 h3).trans_le (H.mono (B.lt _) (B.lt _) (B.mono.monotone hr.2))
  have key : ∀ s t : I, s ≤ t → (α (θ s) = α (θ t) ↔ Q s = Q t) := fun s t hst => by
    rcases t.2.2.eq_or_lt with ht | ht
    · have et : t = 1 := Subtype.ext ht
      subst et
      rcases s.2.2.eq_or_lt with hs | hs
      · have es : s = 1 := Subtype.ext hs
        subst es; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · refine ⟨fun h => absurd h (hlt1 s hs).ne, fun h => absurd h ?_⟩
        have := Blk.to_one K s.2 hs
        rw [show ((1:I):ℝ) = 1 from rfl, Q_one K.prj]; exact this.ne
    · exact lvl_iff_lt B K D H hu hst ht
  rcases le_total s t with h | h
  · exact key s t h
  · rw [eq_comm, key t s h, eq_comm]

/-- **The boundary of a disk is not in the past at the beginning of its visit.** -/
theorem not_shut (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lvl c α) (hu : Conv c) : ¬ frontier C ⊆ c.η '' Iic (θ 0) := by
  intro hf
  have h0 := H.first
  have hz : ∀ t < c.through 0, (0:ℂ) ∉ c.η '' Iic t := fun t ht ⟨x, hx, ex⟩ => h0.2 x (lt_of_le_of_lt hx ht) ex
  have h0C : (0:ℂ) ∉ C := fun h => by
    obtain ⟨r, hr⟩ := B.ran _ le_rfl (h0.1.symm ▸ h)
    exact (B.lt r).ne hr
  have hdis : ∀ w ∈ rm c 0 (θ 0), w ∉ C := by
    intro w hw hwC
    have h1 : rm c 0 (θ 0) ⊆ C := by
      refine N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ⟨w, hw, hwC⟩ ?_
      exact disjoint_left.2 fun x hx hx' => rm_sub 0 (θ 0) hx (hf hx')
    exact h0C (h1 (mem_connectedComponentIn (hz _ (B.lt 0))))
  have h01 : θ 0 < θ 1 := B.mono zero_lt_one
  have heq : rm c 0 (θ 1) = rm c 0 (θ 0) := by
    by_contra hne
    obtain ⟨r, r1, r2, r3⟩ := rm_enter h01 (hz _ (B.lt 1)) hne
    have hpre : c.η ⁻¹' rm c 0 (θ 0) ∈ 𝓝 r := H.area.1.1.continuousAt.preimage_mem_nhds ((rm_open H.area 0 (θ 0)).mem_nhds r3)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hpre
    have h2 : max (θ 0) (r - ε) < r := max_lt r1 (by linarith)
    obtain ⟨p, q, h3, h4, h5, h6⟩ := B.enters H.area.1.1 (le_max_left _ _) h2 r2
    refine hdis _ (hb ?_) (h6 p ⟨le_rfl, h4.le⟩)
    have := (le_max_right _ _).trans_lt h3
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h1 := (H.same (B.lt 1) (B.lt 0)).2 heq
  exact B.clock_start K ⟨zero_le_one, le_rfl⟩ zero_lt_one ((lvl_iff B K D H hu 0 1).1 h1.symm)

/-- **The chord of the disk is a piece of the inward ray.** -/
theorem path_clk (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lvl c α) (hu : Conv c) {S : ℝ → ℂ} (hx : ∀ t, Inc c α t → c.η t = Complex.exp (S (α t))) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ φ '' Icc 0 1 = Icc (α (θ 0)) (α (θ 1)) ∧
      (∀ v ∈ Icc (0:ℝ) 1, f (b.run v) = pt (Complex.exp (S (φ v)))) ∧ ∀ r (hr : r ∈ Icc (0:ℝ) 1), φ (Q r) = α (θ ⟨r, hr⟩) := by
  set A : ℝ → ℝ := fun r => α (θ (projIcc 0 1 zero_le_one r)) with hA
  have hAr : ∀ r (hr : r ∈ Icc (0:ℝ) 1), A r = α (θ ⟨r, hr⟩) := fun r hr => by
    show α (θ (projIcc 0 1 zero_le_one r)) = _
    rw [projIcc_of_mem zero_le_one hr]
  have hAc : ContinuousOn A (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact H.cont.comp_continuous (B.cont.comp continuous_projIcc) fun r => B.lt _
  have hAm : MonotoneOn A (Icc 0 1) := fun r _ t _ hrt =>
    H.mono (B.lt _) (B.lt _) (B.mono.monotone (monotone_projIcc _ hrt))
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_match (B := A) K.prj.mono K.prj.img hAm hAc fun r hr t ht => by
    rw [hAr r hr, hAr t ht]; exact lvl_iff B K D H hu ⟨r, hr⟩ ⟨t, ht⟩
  refine ⟨φ, h1, h2, ?_, fun v hv => ?_, fun r hr => (h4 r hr).trans (hAr r hr)⟩
  · rw [h3, hAr 0 ⟨le_rfl, zero_le_one⟩, hAr 1 ⟨zero_le_one, le_rfl⟩]; rfl
  -- the first time with this value
  have hSc : IsCompact (Icc (0:ℝ) 1 ∩ Q ⁻¹' {v}) := isCompact_Icc.of_isClosed_subset
    (K.prj.contQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hSn : (Icc (0:ℝ) 1 ∩ Q ⁻¹' {v}).Nonempty := by
    have hv' : v ∈ Q '' Icc 0 1 := K.prj.img.symm ▸ hv
    obtain ⟨r, hr, er⟩ := hv'
    exact ⟨r, hr, er⟩
  obtain ⟨m, ⟨hm, em⟩, hmin⟩ := hSc.exists_isLeast hSn
  have em : Q m = v := em
  have hl : ∀ r ∈ Icc (0:ℝ) 1, r < m → Q r ≠ Q m := fun r hr hrm h' => absurd (hmin ⟨hr, h'.trans em⟩) (not_le.2 hrm)
  have e1 : a.run m = b.run v := by
    rw [← em]
    refine K.prj.run m hm fun r hr u hu' h5 h6 h7 => hl r hr h5 ?_
    exact le_antisymm (K.prj.mono hr hm h5.le) (h7 ▸ K.prj.mono hm hu' h6.le)
  have hinc : Inc c α (θ ⟨m, hm⟩) := by
    refine ⟨B.lt _, ?_⟩
    rintro ⟨u, w, h5, h6, hw1, h7⟩
    have hu1 : u < c.through 0 := h5.trans (h6.trans hw1)
    have h8 : α u = α (θ ⟨m, hm⟩) := le_antisymm (H.mono hu1 (B.lt _) h5.le) (h7 ▸ H.mono (B.lt _) hw1 h6.le)
    rcases hm.1.eq_or_lt with h0 | h0
    · -- the start
      have h9 : ∃ r : I, 0 < r ∧ θ r < w := by
        have : ∀ᶠ r in 𝓝 (0:I), θ r < w := B.cont.continuousAt.eventually_lt_const (by
          have : (⟨m, hm⟩ : I) = 0 := Subtype.ext h0.symm
          rw [this] at h6; exact h6)
        have h10 : ∃ᶠ r in 𝓝 (0:I), 0 < r := by
          have : (𝓝[>] (0:I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
          exact (frequently_mem_iff_neBot.2 (by simpa [nhdsWithin] using this) : ∃ᶠ r in 𝓝 (0:I), r ∈ Ioi (0:I))
        exact (h10.and_eventually this).exists
      obtain ⟨r, r1, r2⟩ := h9
      have h10 : (⟨m, hm⟩ : I) < r := by rw [show (⟨m, hm⟩ : I) = 0 from Subtype.ext h0.symm]; exact r1
      have h11 : α (θ ⟨m, hm⟩) = α (θ r) := le_antisymm (H.mono (B.lt _) (B.lt _) (B.mono h10).le)
        ((H.mono (B.lt _) hw1 r2.le).trans (h7 ▸ h8.le))
      have h12 := (lvl_iff B K D H hu _ _).1 h11
      rw [show ((⟨m, hm⟩ : I) : ℝ) = 0 from h0.symm] at h12
      exact B.clock_start K r.2 r1 h12
    · have h9 : ∃ r : I, r < ⟨m, hm⟩ ∧ u < θ r := by
        have : ∀ᶠ r in 𝓝 (⟨m, hm⟩ : I), u < θ r := B.cont.continuousAt.eventually_const_lt h5
        have h10 : ∃ᶠ r in 𝓝 (⟨m, hm⟩ : I), r < ⟨m, hm⟩ := by
          have : (𝓝[<] (⟨m, hm⟩ : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
          exact (frequently_mem_iff_neBot.2 (by simpa [nhdsWithin] using this) : ∃ᶠ r in 𝓝 (⟨m, hm⟩ : I), r ∈ Iio (⟨m, hm⟩ : I))
        exact (h10.and_eventually this).exists
      obtain ⟨r, r1, r2⟩ := h9
      have h11 : α (θ r) = α (θ ⟨m, hm⟩) := le_antisymm (H.mono (B.lt _) (B.lt _) (B.mono r1).le)
        (h8 ▸ H.mono hu1 (B.lt _) r2.le)
      exact hl r r.2 r1 ((lvl_iff B K D H hu _ _).1 h11)
  rw [← e1, show f (a.run m) = _ from B.eq ⟨m, hm⟩, hx _ hinc, ← em, h4 m hm, hAr m hm]

end IGBlueprint.Lib.N50_2Fin.LastZ
