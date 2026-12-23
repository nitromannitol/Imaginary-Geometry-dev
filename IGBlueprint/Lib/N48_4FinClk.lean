import IGBlueprint.Lib.N48_4FinSrv
import IGBlueprint.Lib.N36_2FinGap

/-!
# Node 48.4: the clock of the inward ray in one disk

`Blk.lvl_iff`: in a block the level of the chain is constant exactly where the clock of the chord is constant. `Blk.path`: hence the
chord of the disk is the piece of the inward ray between the levels of the two ends of the block.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin

local notation "I" => unitInterval

/-- **Two clocks with the same flat pieces.** -/
theorem exists_match {Q B : ℝ → ℝ} (hQ : MonotoneOn Q (Icc 0 1)) (hi : Q '' Icc 0 1 = Icc 0 1) (hB : MonotoneOn B (Icc 0 1))
    (hc : ContinuousOn B (Icc 0 1)) (h : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, B r = B t ↔ Q r = Q t) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ φ '' Icc 0 1 = Icc (B 0) (B 1) ∧
      ∀ r ∈ Icc (0:ℝ) 1, φ (Q r) = B r := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs : SurjOn Q (Icc 0 1) (Icc 0 1) := hi.symm.subset
  set φ : ℝ → ℝ := fun v => B (Function.invFunOn Q (Icc 0 1) v) with hφ
  have hm : ∀ v ∈ Icc (0:ℝ) 1, Function.invFunOn Q (Icc 0 1) v ∈ Icc (0:ℝ) 1 := fun v hv => Function.invFunOn_mem (hs hv)
  have he : ∀ v ∈ Icc (0:ℝ) 1, Q (Function.invFunOn Q (Icc 0 1) v) = v := fun v hv => Function.invFunOn_eq (hs hv)
  have hq : ∀ r ∈ Icc (0:ℝ) 1, φ (Q r) = B r := fun r hr => by
    have hv : Q r ∈ Icc (0:ℝ) 1 := hi ▸ mem_image_of_mem Q hr
    exact (h _ (hm _ hv) r hr).2 (he _ hv)
  have hsm : StrictMonoOn φ (Icc 0 1) := fun v hv w hw hvw => by
    have h2 : Function.invFunOn Q (Icc 0 1) v < Function.invFunOn Q (Icc 0 1) w := by
      by_contra hn
      have := hQ (hm w hw) (hm v hv) (not_lt.1 hn)
      rw [he v hv, he w hw] at this
      linarith
    refine lt_of_le_of_ne (hB (hm v hv) (hm w hw) h2.le) fun e => hvw.ne ?_
    rw [← he v hv, ← he w hw]; exact (h _ (hm v hv) _ (hm w hw)).1 e
  have him : φ '' Icc 0 1 = Icc (B 0) (B 1) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨hB h0 (hm v hv) (hm v hv).1, hB (hm v hv) h1 (hm v hv).2⟩
    · obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one hc hy
      exact ⟨Q r, hi ▸ mem_image_of_mem Q hr, hq r hr⟩
  refine ⟨φ, hsm, ?_, him, hq⟩
  have hmp : MapsTo φ (Icc 0 1) (Icc (B 0) (B 1)) := fun v hv => him ▸ mem_image_of_mem φ hv
  have hmo : Monotone hmp.restrict := fun v w hvw => hsm.monotoneOn v.2 w.2 hvw
  have hsu : Function.Surjective hmp.restrict := hmp.restrict_surjective_iff.2 him.symm.subset
  have : Continuous hmp.restrict := hmo.continuous_of_surjective hsu
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp this)

variable {c : Contour} {f : SphereMap} {C : Set ℂ} {a b : Curve} {θ : I → ℝ} {Q : ℝ → ℝ} {e : Inward}

/-- The level is constant if the component of the target does not change. -/
theorem lvl_rm (H : Lev c 0 e) {t s : ℝ} (ht : t < c.through 0) (hs : s < c.through 0) : e.A t = e.A s ↔ rm c 0 t = rm c 0 s := by
  constructor
  · intro h
    ext z
    have h1 := H.dom t ht z
    have h2 := H.dom s hs z
    rw [h] at h1
    exact h1.symm.trans h2
  · intro h
    have h1 : e.U (e.A t) = e.U (e.A s) := TopologicalSpace.Opens.ext (Set.ext fun z => by
      have h1 := H.dom t ht z
      have h2 := H.dom s hs z
      rw [sub_zero] at h1 h2
      rw [h] at h1; exact h1.trans h2.symm)
    have h2 := H.disk (e.A t)
    rw [h1] at h2
    exact N34_5Fin.lvl_eq h2 (H.disk (e.A s))

theorem Lev.first (H : Lev c 0 e) : Blk.First c :=
  ⟨(H.mark _).2 rfl, fun t ht h => ht.ne ((H.mark t).1 h)⟩

namespace Blk

/-- The clock in the open block. -/
theorem lvl_iff_lt (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lev c 0 e) (hu : Conv c) {s t : I}
    (hst : s ≤ t) (ht : (t:ℝ) < 1) : e.A (θ s) = e.A (θ t) ↔ Q s = Q t := by
  have hs : (s:ℝ) < 1 := lt_of_le_of_lt hst ht
  have h0 := Lev.first H
  have hS := fun {p : Sph} (hp : p ∈ half) => B.surv K D H.area h0 hu hs hp
  have hT := fun {p : Sph} (hp : p ∈ half) => B.surv K D H.area h0 hu ht hp
  have cs := exists_cell (isClosed_past a s) pole_mem (K.prj.not_mem hs)
  have ct := exists_cell (isClosed_past a t) pole_mem (K.prj.not_mem ht)
  rw [lvl_rm H (B.lt s) (B.lt t), K.prj.inj s s.2 t t.2]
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

theorem to_one (K : Cho a b Q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (h : s < 1) : Q s < 1 := by
  refine lt_of_le_of_ne (K.prj.mapsQ hs).2 fun hq => ?_
  have h1 := K.prj.sv s hs
  have c1 := exists_cell (isClosed_past a s) pole_mem (K.prj.not_mem h)
  rw [hq, sv_empty (show pole ∈ Past b 1 from ⟨1, ⟨zero_le_one, le_rfl⟩, K.prj.fin⟩)] at h1
  exact c1.nonempty.ne_empty h1

/-- **The clock in a block.** -/
theorem lvl_iff (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lev c 0 e) (hu : Conv c) (s t : I) :
    e.A (θ s) = e.A (θ t) ↔ Q s = Q t := by
  have hlt1 : ∀ s : I, (s:ℝ) < 1 → e.A (θ s) < e.A (θ 1) := fun s hs => by
    have h1 := to_one K s.2 hs
    have hs' : Q s < Q 1 := by rw [Q_one K.prj]; exact h1
    obtain ⟨m, m1, m2⟩ := exists_between hs'
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hs.le (K.prj.contQ.mono (Icc_subset_Icc_left s.2.1)) ⟨m1.le, m2.le⟩
    have hrI : r ∈ I := ⟨s.2.1.trans hr.1, hr.2⟩
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h => m2.ne (h ▸ rfl)
    have h2 : e.A (θ s) ≤ e.A (θ ⟨r, hrI⟩) := H.mono (B.lt _) (B.lt _) (B.mono.monotone hr.1)
    have h3 : e.A (θ s) ≠ e.A (θ ⟨r, hrI⟩) := fun h => m1.ne ((B.lvl_iff_lt K D H hu (show s ≤ ⟨r, hrI⟩ from hr.1) hr1).1 h)
    exact (lt_of_le_of_ne h2 h3).trans_le (H.mono (B.lt _) (B.lt _) (B.mono.monotone hr.2))
  have key : ∀ s t : I, s ≤ t → (e.A (θ s) = e.A (θ t) ↔ Q s = Q t) := fun s t hst => by
    rcases t.2.2.eq_or_lt with ht | ht
    · have et : t = 1 := Subtype.ext ht
      subst et
      rcases s.2.2.eq_or_lt with hs | hs
      · have es : s = 1 := Subtype.ext hs
        subst es; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · refine ⟨fun h => absurd h (hlt1 s hs).ne, fun h => absurd h ?_⟩
        have := to_one K s.2 hs
        rw [show ((1:I):ℝ) = 1 from rfl, Q_one K.prj]; exact this.ne
    · exact B.lvl_iff_lt K D H hu hst ht
  rcases le_total s t with h | h
  · exact key s t h
  · rw [eq_comm, key t s h, eq_comm]

/-- The curve of the block enters the disk at once. -/
theorem clock_start (B : Blk c f C a θ) (K : Cho a b Q) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (h : 0 < r) : Q 0 ≠ Q r := by
  intro hq
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := (K.prj.inj 0 h0 r hr).1 hq
  obtain ⟨w, w1, w2, w3⟩ := B.dense 0 ⟨r, hr⟩ h
  have hp : Past a 0 = {pt 0} := by
    unfold Past; rw [Icc_self, image_singleton, B.start]
  have hd : half \ Past a 0 = half := by
    rw [hp]; refine sdiff_singleton_eq_self ?_
    rintro ⟨z, hz, ez⟩
    have : z = 0 := OnePoint.coe_injective ez
    rw [this] at hz; exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hz)
  have cs := exists_cell (isClosed_past a 0) pole_mem (K.prj.not_mem zero_lt_one)
  have hall : Sv (Past a 0) pole = half := by
    obtain ⟨z, hz⟩ := cs.nonempty
    rw [cs.comp_eq hz, hd]
    exact N1_2.isRegion_half.2.isPreconnected.connectedComponentIn (cs.sub hz).1
  have w4 : a.run w ∈ Sv (Past a r) pole := h1 ▸ hall ▸ w3
  by_cases hm : pole ∈ Past a r
  · rw [sv_empty hm] at w4; exact w4
  · exact ((exists_cell (isClosed_past a r) pole_mem hm).sub w4).2 ⟨w, ⟨w.2.1, w2.le⟩, rfl⟩

/-- **The chord of the disk is a piece of the inward ray.** -/
theorem path (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lev c 0 e) (hu : Conv c) (hI : e.I = Iio (c.through 0))
    (hη : ∀ t ∈ e.I, e.η t = c.η t) {x : PlaneRay} (hx : ∀ t, e.increasingAt t → invert (pt (e.η t)) = pt (x.η (e.A t))) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ φ '' Icc 0 1 = Icc (e.A (θ 0)) (e.A (θ 1)) ∧
      ∀ v ∈ Icc (0:ℝ) 1, invert (f (b.run v)) = pt (x.η (φ v)) := by
  set A : ℝ → ℝ := fun r => e.A (θ (projIcc 0 1 zero_le_one r)) with hA
  have hAr : ∀ r (hr : r ∈ Icc (0:ℝ) 1), A r = e.A (θ ⟨r, hr⟩) := fun r hr => by
    show e.A (θ (projIcc 0 1 zero_le_one r)) = _
    rw [projIcc_of_mem zero_le_one hr]
  have hAc : ContinuousOn A (Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact H.cont.comp_continuous (B.cont.comp continuous_projIcc) fun r => B.lt _
  have hAm : MonotoneOn A (Icc 0 1) := fun r _ t _ hrt =>
    H.mono (B.lt _) (B.lt _) (B.mono.monotone (monotone_projIcc _ hrt))
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_match (B := A) K.prj.mono K.prj.img hAm hAc fun r hr t ht => by
    rw [hAr r hr, hAr t ht]; exact B.lvl_iff K D H hu ⟨r, hr⟩ ⟨t, ht⟩
  refine ⟨φ, h1, h2, ?_, fun v hv => ?_⟩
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
  have hinc : e.increasingAt (θ ⟨m, hm⟩) := by
    refine ⟨hI ▸ B.lt _, ?_⟩
    rintro ⟨u, hu1, w, hw1, h5, h6, h7⟩
    rw [hI] at hu1 hw1
    have h8 : e.A u = e.A (θ ⟨m, hm⟩) := le_antisymm (H.mono hu1 (B.lt _) h5.le) (h7 ▸ H.mono (B.lt _) hw1 h6.le)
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
      have h11 : e.A (θ ⟨m, hm⟩) = e.A (θ r) := le_antisymm (H.mono (B.lt _) (B.lt _) (B.mono h10).le)
        ((H.mono (B.lt _) hw1 r2.le).trans (h7 ▸ h8.le))
      have h12 := (B.lvl_iff K D H hu _ _).1 h11
      rw [show ((⟨m, hm⟩ : I) : ℝ) = 0 from h0.symm] at h12
      exact B.clock_start K r.2 r1 h12
    · have h9 : ∃ r : I, r < ⟨m, hm⟩ ∧ u < θ r := by
        have : ∀ᶠ r in 𝓝 (⟨m, hm⟩ : I), u < θ r := B.cont.continuousAt.eventually_const_lt h5
        have h10 : ∃ᶠ r in 𝓝 (⟨m, hm⟩ : I), r < ⟨m, hm⟩ := by
          have : (𝓝[<] (⟨m, hm⟩ : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
          exact (frequently_mem_iff_neBot.2 (by simpa [nhdsWithin] using this) : ∃ᶠ r in 𝓝 (⟨m, hm⟩ : I), r ∈ Iio (⟨m, hm⟩ : I))
        exact (h10.and_eventually this).exists
      obtain ⟨r, r1, r2⟩ := h9
      have h11 : e.A (θ r) = e.A (θ ⟨m, hm⟩) := le_antisymm (H.mono (B.lt _) (B.lt _) (B.mono r1).le)
        (h8 ▸ H.mono hu1 (B.lt _) r2.le)
      exact hl r r.2 r1 ((B.lvl_iff K D H hu _ _).1 h11)
  have h5 := hx _ hinc
  rw [hη _ hinc.1] at h5
  rw [← e1, show f (a.run m) = _ from B.eq ⟨m, hm⟩, h5, ← em, h4 m hm, hAr m hm]

end Blk

end IGBlueprint.Lib.N48_4Fin
