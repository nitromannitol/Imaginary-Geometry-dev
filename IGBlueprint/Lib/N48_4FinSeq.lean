import IGBlueprint.Lib.N48_4FinRay
import IGBlueprint.Lib.N48_4FinClk

/-!
# Node 48.4: the lenses of the past are visited in the order of the chain

`Blk.sep`: the time intervals of two disjoint disks do not overlap. `Blk.not_shut`: at the beginning of the visit of a disk its boundary is not
in the past. `seq`: of two lenses the one which is farther from the target is visited first.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin (past_eq tr_closure)
open IGBlueprint.Lib.N36_2Fin (Lev rm rm_open rm_sub rm_enter)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap Cell.free
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "I" => unitInterval

variable {c : Contour} {f f' : SphereMap} {C C' : Set ℂ} {a a' b b' : Curve} {θ θ' : I → ℝ} {Q Q' : ℝ → ℝ} {l : Inward}

namespace Blk

/-- In each time interval of the block there is an interval in the disk. -/
theorem enters (B : Blk c f C a θ) (hc : Continuous c.η) {x y : ℝ} (hx : θ 0 ≤ x) (hxy : x < y) (hy : y ≤ θ 1) :
    ∃ p q, x < p ∧ p < q ∧ q < y ∧ ∀ t ∈ Icc p q, c.η t ∈ C := by
  have hran : Icc (θ 0) (θ 1) ⊆ range θ := by
    have := isPreconnected_univ.image θ B.cont.continuousOn
    rw [image_univ] at this
    exact this.ordConnected.out ⟨0, rfl⟩ ⟨1, rfl⟩
  obtain ⟨s, rfl⟩ := hran ⟨hx, hxy.le.trans hy⟩
  obtain ⟨t, rfl⟩ := hran ⟨hx.trans hxy.le, hy⟩
  obtain ⟨r, r1, r2, r3⟩ := B.dense s t (B.mono.lt_iff_lt.1 hxy)
  have h1 : c.η (θ r) ∈ C := by
    obtain ⟨h1, h2⟩ := B.inC r3
    rw [B.eq] at h2; exact h2
  have h2 : c.η ⁻¹' C ∈ 𝓝 (θ r) := hc.continuousAt.preimage_mem_nhds (B.opn.mem_nhds h1)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h2
  obtain ⟨q, q1, q2⟩ := exists_between (lt_min (B.mono r2) (show θ r < θ r + ε by linarith))
  refine ⟨θ r, q, B.mono r1, q1, q2.trans_le (min_le_left _ _), fun t ht => hb ?_⟩
  have := q2.trans_le (min_le_right _ _)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- **The time intervals of two disjoint disks do not overlap.** -/
theorem sep (B : Blk c f C a θ) (B' : Blk c f' C' a' θ') (hc : Continuous c.η) (hd : Disjoint C C') : θ 1 ≤ θ' 0 ∨ θ' 1 ≤ θ 0 := by
  by_contra hn
  push Not at hn
  have h1 : max (θ 0) (θ' 0) < min (θ 1) (θ' 1) := max_lt (lt_min (B.mono zero_lt_one) hn.2) (lt_min hn.1 (B'.mono zero_lt_one))
  obtain ⟨p, q, h2, h3, h4, h5⟩ := B.enters hc (le_max_left _ _) h1 (min_le_left _ _)
  obtain ⟨p', q', h6, h7, h8, h9⟩ := B'.enters hc ((le_max_right _ _).trans h2.le) h3 (h4.le.trans (min_le_right _ _))
  exact disjoint_left.1 hd (h5 p' ⟨h6.le, (h7.trans h8).le⟩) (h9 p' ⟨le_rfl, h7.le⟩)

theorem start_not (B : Blk c f C a θ) : c.η (θ 0) ∉ C := fun h => by
  have h1 := B.eq 0
  rw [show ((0:I):ℝ) = 0 from rfl, B.start] at h1
  have h2 : pt 0 ∈ half := B.bd (pt 0) (by have := real_mem 0; simpa [realPt] using this) (h1 ▸ ⟨_, h, rfl⟩)
  obtain ⟨z, hz, ez⟩ := h2
  have : z = 0 := OnePoint.coe_injective ez
  rw [this] at hz
  exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hz)

/-- Before the start the disk is not visited. -/
theorem past_off (B : Blk c f C a θ) {w : ℂ} (hw : w ∈ C) : w ∉ c.η '' Iic (θ 0) := by
  rintro ⟨t, ht, rfl⟩
  obtain ⟨r, rfl⟩ := B.ran t (le_trans ht (B.lt 0).le) hw
  have : r = 0 := le_antisymm (B.mono.le_iff_le.1 ht) r.2.1
  subst this
  exact B.start_not hw

/-- **The boundary of a disk is not in the past at the beginning of its visit.** -/
theorem not_shut (B : Blk c f C a θ) (K : Cho a b Q) (D : Door c f θ) (H : Lev c 0 l) (hu : Conv c) : ¬ frontier C ⊆ c.η '' Iic (θ 0) := by
  intro hf
  have h0 := Lev.first H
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
  have h1 := (lvl_rm H (B.lt 1) (B.lt 0)).2 heq
  exact B.clock_start K ⟨zero_le_one, le_rfl⟩ zero_lt_one ((B.lvl_iff K D H hu 0 1).1 h1.symm)

end Blk

/-- The points of a cell in the plane. -/
def img (J : Set ℂ) : Set ℂ := Complex.exp '' (pk ⁻¹' J)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {d : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}

/-- **Of two lenses the outer one is visited first.** -/
theorem seq (W : World k e e' S) (hS : Dense S) (F : Full e e' S c c.through) (hv : (0:ℂ) ∈ S) (hd : Alt (e 0) (e' 0) d) (H : Str A P)
    (ha : A.pos = line (e 0) 0) (hc : P.pos = line (e' 0) (0 + 1 - d)) (Z : Cell A.pos P.pos s₀ s₁ t₀ t₁)
    (Z' : Cell A.pos P.pos s₀' s₁' t₀' t₁') (hs : s₁ ≤ s₀') (hbd : Bornology.IsBounded (pk ⁻¹' jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁')))
    (hdis : Disjoint (img (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁))) (img (jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁'))))
    (B : Blk c f (img (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁))) a θ)
    (B' : Blk c f' (img (jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁'))) a' θ') (K' : Cho a' b' Q') (D' : Door c f' θ')
    (hL : Lev c 0 l) (hu : Blk.Conv c) : θ' 1 ≤ θ 0 := by
  have hcη : Continuous c.η := F.area.1.1
  refine (B.sep B' hcη hdis).resolve_left fun h => ?_
  set J := jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)
  set J' := jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁') with hJ'
  have hj := H.jor Z
  have hj' := H.jor Z'
  -- a point of the inner lens
  obtain ⟨q, hqC, hqS⟩ : (img J ∩ S).Nonempty := by
    refine hS.inter_open_nonempty _ B.opn ?_
    obtain ⟨z, hz⟩ : (pt '' img J).Nonempty := ⟨_, B.unif.2.2.1.mapsTo (show pt Complex.I ∈ half from ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp, rfl⟩)⟩
    obtain ⟨w, hw, -⟩ := hz
    exact ⟨w, hw⟩
  obtain ⟨α, hα, hαq⟩ := hqC
  have hq0 : q ≠ 0 := hαq ▸ Complex.exp_ne_zero α
  obtain ⟨d', hd'⟩ := W.alt q hqS
  -- its time
  have hTq : c.through q ≤ θ' 0 := by
    obtain ⟨p, hp, ep⟩ := B.unif.2.2.1.surjOn (show pt q ∈ pt '' img J from ⟨q, ⟨α, hα, hαq⟩, rfl⟩)
    have hpr : p ∈ a.trace := B.trace ▸ subset_closure hp
    obtain ⟨r, hr, rfl⟩ := hpr
    have h1 : c.η (θ ⟨r, hr⟩) = q := OnePoint.coe_injective ((B.eq ⟨r, hr⟩).symm.trans ep)
    rw [← F.once q hqS _ h1]
    exact (B.mono.monotone (show (⟨r, hr⟩ : I) ≤ 1 from hr.2)).trans h
  have hrays : tr (pth e q) q ∪ tr (pth e' q) q ⊆ c.η '' Iic (θ' 0) := by
    refine (tr_closure W hqS hd').trans (inter_subset_left.trans ?_)
    rw [← past_eq W hS F hqS hd']
    exact image_mono (Iic_subset_Iic.2 hTq)
  have hTc : IsClosed (c.η '' Iic (θ' 0)) := N34_5Fin.Rea.past_closed F.area _
  obtain ⟨g1, g2⟩ := both_sides W hqS hv hq0 hd H ha hc Z Z' hs (T := c.η '' Iic (θ' 0))
    (fun r => hrays (.inl (.inr (mem_range_self r)))) (fun r => hrays (.inr (.inr (mem_range_self r))))
    (fun w hw => by rw [add_zero]; exact B'.past_off ⟨w, hw, rfl⟩) hα (by rw [add_zero]; exact hαq)
  refine B'.not_shut K' D' hL hu fun p hp => ?_
  have hp1 : p ∉ img J' := fun h => by
    have := disjoint_frontier_iff_isOpen.2 B'.opn
    exact disjoint_left.1 this hp h
  have hcl : closure (img J') ⊆ Complex.exp '' closure (pk ⁻¹' J') :=
    closure_minimal (image_mono subset_closure) (hbd.isCompact_closure.image Complex.continuous_exp).isClosed
  obtain ⟨w, hw, rfl⟩ := hcl hp.1
  have hw1 : pk w ∈ frontier J' := by
    refine ⟨?_, fun h => hp1 ⟨w, (interior_subset h : pk w ∈ J'), rfl⟩⟩
    exact continuous_pk.closure_preimage_subset _ hw
  rw [hJ', InteractingSLE.WangWu.frontier_jordanIn hj'] at hw1
  have key : ∀ {g : ℝ → ℂ} {p₀ p₁ : ℝ}, Continuous g → 0 ≤ p₀ → p₀ < p₁ → p₁ ≤ 1 →
      (∀ y ∈ Ioo p₀ p₁, Complex.exp (g (lt y)) + 0 ∈ c.η '' Iic (θ' 0)) → ∀ y ∈ Icc p₀ p₁, lineArc g y = pk w →
      Complex.exp w ∈ c.η '' Iic (θ' 0) := by
    intro g p₀ p₁ hg h0 h01 h1 hall y hy ey
    have hyi : y ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam ⟨h0.trans hy.1, hy.2.trans h1⟩ (ey ▸ pk_mem w)
    rw [lineArc_mid hyi] at ey
    have hco : ContinuousAt (fun y => Complex.exp (g (lt y))) y :=
      (Complex.continuous_exp.comp hg).continuousAt.comp (f := lt) (continuousOn_lt.continuousAt (Ioo_mem_nhds hyi.1 hyi.2))
    have h2 := (hco.continuousWithinAt (s := Ioo p₀ p₁)).mem_closure (by rw [closure_Ioo h01.ne]; exact hy)
      (t := c.η '' Iic (θ' 0)) fun y hy => by have := hall y hy; rwa [add_zero] at this
    rw [hTc.closure_eq] at h2
    rw [← pk_injective ey]; exact h2
  rcases hw1 with ⟨y, hy, ey⟩ | ⟨y, hy, ey⟩
  · exact key H.la.cont Z'.s0 Z'.slt Z'.s1 g1 y hy ey
  · exact key H.lc.cont Z'.t0 Z'.tlt Z'.t1 g2 y hy ey

end IGBlueprint.Lib.N48_4Fin
