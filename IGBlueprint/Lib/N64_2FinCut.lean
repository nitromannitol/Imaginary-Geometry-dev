import IGBlueprint.Lib.N64_2FinDefs
import IGBlueprint.Lib.N51_1FinTreFwd
import IGBlueprint.Lib.N51_1FinTreBdy
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 64.2: the cut of a branch which runs through a cell

`Lay X c F a b θ`: the curve `X` runs through the cell `F '' half` during `[a,b]`, and there it is the image of the chord `c`; `θ` is the
change of the clock. `lay_cut`: if `c` visits the whole boundary, the cut of a target in the cell is the image of the cut for `c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Av av_iff av_time Cut trace_past atPoint_sub atPoint_open mem_atPoint split_prefix prefix_of_strict strict_part atPoint_anti)
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono Cell Sv exists_cell)

local notation "I" => unitInterval

/-- The curve `X` in the cell. -/
structure Lay (X c : Curve) (F : SphereMap) (a b : ℝ) (θ : ℝ → ℝ) : Prop where
  ha : 0 ≤ a
  hb : b ≤ 1
  cont : ContinuousOn F (closure half)
  inj : InjOn F (closure half)
  hf : MapsTo F half half
  cl : MapsTo F (closure half) (closure half)
  opn : IsOpen (F '' half)
  cs : c.trace ⊆ closure half
  c0 : c.start = pt 0
  mono : StrictMonoOn θ I
  surj : ∀ t ∈ Icc a b, ∃ s ∈ I, θ s = t
  t0 : θ 0 = a
  t1 : θ 1 = b
  run : ∀ s ∈ I, X.run (θ s) = F (c.run s)
  part : ∀ s ∈ I, (X.part 0 a).join ((c.part 0 s).map F) = X.part 0 (θ s)
  first : ∀ r ∈ Icc 0 a, X.run r ∈ F '' closure half → X.run r = F (pt 0)
  last : ∀ r ∈ Ico 0 b, X.run r ≠ F pole

variable {X c c' Y : Curve} {F : SphereMap} {a b s : ℝ} {θ : ℝ → ℝ} {e : Sph} {q u : ℂ}

/-- **A later point near the component of `u` makes the end available.** -/
theorem av_later (hE : N51_1Fin.Tre.Runs X e) {t r : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc t 1) (hX : X.trace ⊆ closure half) (hy : X.run r ∉ Past X t)
    {W : Set Sph} (hW : W ⊆ half \ Past X t) (hWc : IsPreconnected W) (hu : pt u ∈ W) (hyW : X.run r ∈ closure W) :
    Av e (pt u) (X.part 0 t) := by
  have htI : t ∈ I := ⟨ht.1, ht.2.le⟩
  have hrI : r ∈ I := ⟨ht.1.trans hr.1, hr.2⟩
  obtain ⟨W₁, w1, w2, w3, w4⟩ := hE.2 t ht
  have hc := exists_cell (isClosed_past X t) (hX ⟨r, hrI, rfl⟩) hy
  obtain ⟨N, n1, n2, n3⟩ := hc.near
  have key : ∀ V : Set Sph, V ⊆ half \ Past X t → IsPreconnected V → X.run r ∈ closure V → V ⊆ Sv (Past X t) (X.run r) := fun V h1 h2 h3 => by
    obtain ⟨p, hp, hpV⟩ := mem_closure_iff.1 h3 N n1 n2
    rw [hc.comp_eq (n3 ⟨hp, (h1 hpV).1⟩)]
    exact h2.subset_connectedComponentIn hpV h1
  have eP := trace_past X htI
  refine ⟨?_, ?_, Sv (Past X t) (X.run r), ?_, closure_mono (key W₁ w1 w2 (w4 r hr)) w3, subset_closure (key W hW hWc hyW hu)⟩
  · rw [eP]; rintro ⟨r', hr', h1⟩
    exact absurd (hE.1.2 r' ⟨hr'.1, hr'.2.trans ht.2.le⟩ h1) (hr'.2.trans_lt ht.2).ne
  · rw [eP]; exact (hW hu).2
  · rw [eP]; obtain ⟨x, hx, h1⟩ := hc.comp; exact ⟨x, hc.sub hx, h1⟩

namespace Lay

variable (L : Lay X c F a b θ)
include L

theorem mem {s : ℝ} (hs : s ∈ I) : θ s ∈ Icc a b :=
  ⟨L.t0 ▸ L.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1, L.t1 ▸ L.mono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2⟩

theorem lt {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : θ s < b := L.t1 ▸ L.mono ⟨hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hs.2

theorem hab : a < b := L.t0 ▸ L.lt ⟨le_rfl, zero_lt_one⟩

/-- The past up to a time in the cell. -/
theorem past_eq {s : ℝ} (hs : s ∈ I) : Past X (θ s) = Past X a ∪ F '' Past c s := by
  have h1 := L.mem hs
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases le_total r a with h2 | h2
    · exact Or.inl ⟨r, ⟨hr.1, h2⟩, rfl⟩
    · obtain ⟨s', hs', rfl⟩ := L.surj _ ⟨h2, hr.2.trans h1.2⟩
      exact Or.inr ⟨_, ⟨s', ⟨hs'.1, (L.mono.le_iff_le hs' hs).1 hr.2⟩, rfl⟩, (L.run s' hs').symm⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨_, ⟨s', hs', rfl⟩, rfl⟩)
    · exact ⟨r, ⟨hr.1, hr.2.trans h1.1⟩, rfl⟩
    · have h2 : s' ∈ I := ⟨hs'.1, hs'.2.trans hs.2⟩
      exact ⟨θ s', ⟨L.ha.trans (L.mem h2).1, L.mono.monotoneOn h2 hs hs'.2⟩, L.run s' h2⟩

theorem zero_mem {s : ℝ} (hs : 0 ≤ s) : pt 0 ∈ Past c s := ⟨0, ⟨le_rfl, hs⟩, L.c0⟩

/-- The branch up to the entrance does not meet the open cell. -/
theorem open_off {t : ℝ} (ht : t ≤ a) : F '' half ⊆ half \ Past X t := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨L.hf hx, ?_⟩
  rintro ⟨r, hr, h1⟩
  have h2 := L.first r ⟨hr.1, hr.2.trans ht⟩ ⟨x, subset_closure hx, h1.symm⟩
  have h3 := L.inj (subset_closure hx) N17_2Chart.pt_zero_mem (h1.symm.trans h2)
  rw [h3] at hx
  obtain ⟨z, hz, h4⟩ := hx
  rw [OnePoint.coe_injective h4] at hz; exact lt_irrefl (0:ℝ) hz

/-- A point of the closed cell is on the past only as the image of a point of the past of the chord. -/
theorem off {s : ℝ} (hs : s ∈ I) {x : Sph} (hx : x ∈ closure half) (h : x ∉ Past c s) : F x ∉ Past X (θ s) := by
  rw [L.past_eq hs]
  rintro (⟨r, hr, h1⟩ | ⟨y, hy, h1⟩)
  · have h2 := L.first r hr ⟨x, hx, h1.symm⟩
    exact h (L.inj hx N17_2Chart.pt_zero_mem (h1.symm.trans h2) ▸ L.zero_mem hs.1)
  · obtain ⟨r, hr, rfl⟩ := hy
    exact h (L.inj (L.cs ⟨r, ⟨hr.1, hr.2.trans hs.2⟩, rfl⟩) hx h1 ▸ ⟨r, hr, rfl⟩)

theorem inner_off {s : ℝ} (hs : s ∈ I) {W : Set Sph} (hW : W ⊆ half \ Past c s) : F '' W ⊆ half \ Past X (θ s) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨L.hf (hW hx).1, L.off hs (subset_closure (hW hx).1) (hW hx).2⟩

/-- **The end of the branch is available before the cut.** -/
theorem avail (hE : N51_1Fin.Tre.Runs X e) (hX : X.trace ⊆ closure half) (hbd : frontier half ⊆ c.trace) (hq : q ∈ H) (Fq : F (pt q) = pt u)
    (hs : s ∈ Ico (0:ℝ) 1) (hc : Cut c' (c.part 0 s) q) {t : ℝ} (ht : t ∈ Ico 0 (θ s)) : Av e (pt u) (X.part 0 t) := by
  have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
  have ht1 : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, ht.2.trans ((L.lt hs).trans_le L.hb)⟩
  rcases le_total t a with h1 | h1
  · -- before the entrance
    have hb0 : 0 ≤ b := L.ha.trans L.hab.le
    have h2 : X.run b = F pole := by
      have h3 := L.run 1 ⟨zero_le_one, le_rfl⟩
      rw [L.t1] at h3
      rw [h3]
      obtain ⟨r, hr, h4⟩ := hbd N17_2Far.pole_mem_frontier
      have h5 := L.run r hr
      rw [h4] at h5
      have h6 : θ r = b := le_antisymm (L.mem hr).2 (not_lt.1 fun h7 => L.last _ ⟨L.ha.trans (L.mem hr).1, h7⟩ h5)
      rw [← L.t1] at h6
      have h7 := L.mono.injOn hr ⟨zero_le_one, le_rfl⟩ h6
      rw [← h7, h4]
    refine av_later (r := b) hE ht1 ⟨h1.trans L.hab.le, L.hb⟩ hX ?_ (L.open_off h1) ?_ ⟨pt q, ⟨q, hq, rfl⟩, Fq⟩ ?_
    · rw [h2]; rintro ⟨r, hr, h3⟩
      exact L.last r ⟨hr.1, (hr.2.trans h1).trans_lt L.hab⟩ h3
    · exact (N1_2.isRegion_half.2.isPreconnected).image _ (L.cont.mono subset_closure)
    · rw [h2]
      exact L.cont.image_closure ⟨pole, N17_2Chart.pole_mem, rfl⟩
  · -- in the cell
    obtain ⟨s', hs', rfl⟩ := L.surj _ ⟨h1, ht.2.le.trans (L.lt hs).le⟩
    have h2 : s' < s := (L.mono.lt_iff_lt hs' hsI).1 ht.2
    have hs0 : 0 < s := hs'.1.trans_lt h2
    have hB : (c.part 0 s').StrictPrefix (c.part 0 s) := by
      have h3 : s' / s ∈ Ico (0:ℝ) 1 := ⟨div_nonneg hs'.1 hs0.le, (div_lt_one hs0).2 h2⟩
      have h4 := strict_part hc.len h3
      rwa [N1_1.part_part c hsI ⟨h3.1, h3.2.le⟩, mul_div_cancel₀ _ hs0.ne'] at h4
    obtain ⟨x, ⟨hx, hxB⟩, hxU⟩ := hc.yes _ hB
    rw [trace_past c hs'] at hxB
    obtain ⟨r, hr, rfl⟩ := hbd hx
    have h3 : s' < r := by
      by_contra hn
      exact hxB ⟨r, ⟨hr.1, not_lt.1 hn⟩, rfl⟩
    have hW : (c.part 0 s').atPoint q ⊆ half \ Past c s' := by
      have := atPoint_sub (B := c.part 0 s') (q := q); rwa [trace_past c hs'] at this
    have hqs : pt q ∈ (c.part 0 s').atPoint q := mem_atPoint hq fun h => hc.off (N49_3Fin.trace_prefix hB.1 h)
    refine av_later (r := θ r) (W := F '' (c.part 0 s').atPoint q) hE ht1 ⟨(L.mono hs' hr h3).le, (L.mem hr).2.trans L.hb⟩ hX ?_
      (L.inner_off hs' hW) ?_ ⟨_, hqs, Fq⟩ ?_
    · rw [L.run r hr]; exact L.off hs' (frontier_subset_closure hx) hxB
    · exact isPreconnected_connectedComponentIn.image _ (L.cont.mono fun y hy => subset_closure (hW hy).1)
    · rw [L.run r hr]
      have h4 : closure ((c.part 0 s').atPoint q) ⊆ closure half := closure_mono fun y hy => (hW hy).1
      exact (L.cont.mono h4).image_closure ⟨_, hxU, rfl⟩

/-- **The component at the cut** is the image of the component for the chord. -/
theorem comp_eq (Fq : F (pt q) = pt u) (hs : s ∈ I) (hc : Cut c' (c.part 0 s) q) :
    (X.part 0 (θ s)).atPoint u = F '' (c.part 0 s).atPoint q := by
  have hsI := L.mem hs
  have hθ : θ s ∈ I := ⟨L.ha.trans hsI.1, hsI.2.trans L.hb⟩
  have hW : (c.part 0 s).atPoint q ⊆ half \ Past c s := by
    have := atPoint_sub (B := c.part 0 s) (q := q); rwa [trace_past c hs] at this
  have hcl : closure ((c.part 0 s).atPoint q) ⊆ closure half := closure_mono fun y hy => (hW hy).1
  have hm : pt u ∈ F '' (c.part 0 s).atPoint q := ⟨_, hc.mem, Fq⟩
  have hsub := L.inner_off hs hW
  have hO : IsOpen (F '' (c.part 0 s).atPoint q) := by
    have h1 : F '' (c.part 0 s).atPoint q = F '' half \ F '' (closure half \ (c.part 0 s).atPoint q) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, (hW hx).1, rfl⟩, ?_⟩
        rintro ⟨x', hx', h2⟩
        exact hx'.2 (L.inj hx'.1 (subset_closure (hW hx).1) h2 ▸ hx)
      · rintro ⟨⟨x, hx, rfl⟩, h2⟩
        by_contra h3
        exact h2 ⟨x, ⟨subset_closure hx, fun h4 => h3 ⟨x, h4, rfl⟩⟩, rfl⟩
    rw [h1]
    exact L.opn.sdiff ((isClosed_closure.sdiff atPoint_open).isCompact.image_of_continuousOn (L.cont.mono sdiff_subset)).isClosed
  have hP : IsPreconnected (F '' (c.part 0 s).atPoint q) :=
    isPreconnected_connectedComponentIn.image _ (L.cont.mono fun y hy => subset_closure (hW hy).1)
  refine Subset.antisymm ?_ ?_
  · -- the image is relatively closed
    have h1 : closure (F '' (c.part 0 s).atPoint q) ⊆ F '' (c.part 0 s).atPoint q ∪ Past X (θ s) := by
      have h2 : closure (F '' (c.part 0 s).atPoint q) ⊆ F '' closure ((c.part 0 s).atPoint q) :=
        closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (L.cont.mono hcl)).isClosed
      refine h2.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases h3 : x ∈ (c.part 0 s).atPoint q
      · exact Or.inl ⟨x, h3, rfl⟩
      · refine Or.inr ?_
        rw [L.past_eq hs]
        refine Or.inr ⟨x, ?_, rfl⟩
        rw [← trace_past c hs]
        by_contra hn
        by_cases h4 : x ∈ half
        · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ (N49_3Fin.isOpen_off (c.part 0 s)).connectedComponentIn (mem_connectedComponentIn ⟨h4, hn⟩)
          refine h3 ?_
          rw [show (c.part 0 s).atPoint q = _ from (connectedComponentIn_eq hy').trans (connectedComponentIn_eq hy).symm]
          exact mem_connectedComponentIn ⟨h4, hn⟩
        · exact hc.no ⟨x, ⟨by rw [N36_2Fin.isOpen_half.frontier_eq]; exact ⟨hcl hx, h4⟩, hn⟩, hx⟩
    have h2 : (X.part 0 (θ s)).atPoint u ⊆ half \ Past X (θ s) := by
      have := atPoint_sub (B := X.part 0 (θ s)) (q := u); rwa [trace_past X hθ] at this
    have h3 := (isPreconnected_connectedComponentIn (x := pt u) (F := half \ (X.part 0 (θ s)).trace)).subset_or_subset hO
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun y hy => by
        by_cases h4 : y ∈ F '' (c.part 0 s).atPoint q
        · exact Or.inl h4
        · exact Or.inr fun h5 => (h1 h5).elim h4 (h2 hy).2)
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd (subset_closure hm) (h3 (mem_connectedComponentIn ⟨(hsub hm).1, by rw [trace_past X hθ]; exact (hsub hm).2⟩))
  · refine hP.subset_connectedComponentIn hm ?_
    rw [trace_past X hθ]; exact hsub

/-- **The cut of the target in the cell.** -/
theorem lay_cut (hE : N51_1Fin.Tre.Runs X e) (he : e ∈ frontier half) (h0 : X.start = pt 0) (hX : X.trace ⊆ closure half) (hbd : frontier half ⊆ c.trace)
    (hq : q ∈ H) (hu : u ∈ H) (Fq : F (pt q) = pt u) (hs : s ∈ Ico (0:ℝ) 1) (hc : Cut c' (c.part 0 s) q)
    (hsp : X.toSplit half e (pt u) = Y.toSplit half e (pt u)) : Cut Y (X.part 0 (θ s)) u := by
  have hsI : s ∈ I := ⟨hs.1, hs.2.le⟩
  have hm := L.mem hsI
  have hθ : θ s ∈ I := ⟨L.ha.trans hm.1, hm.2.trans L.hb⟩
  have hs0 : 0 < s := by
    have h1 := hc.len
    rw [N1_1.Lc_part c hsI] at h1
    refine lt_of_le_of_ne hs.1 fun h2 => ?_
    rw [← h2, zero_mul] at h1; exact lt_irrefl _ h1
  have hθ0 : 0 < θ s := L.ha.trans_lt (L.t0 ▸ L.mono ⟨le_rfl, zero_le_one⟩ hsI hs0)
  have hco := L.comp_eq Fq hsI hc
  have hav := fun t ht => L.avail (t := t) hE hX hbd hq Fq hs hc ht
  have hne : X.start ≠ X.finish := hE.1.ne
  have hLX : 0 < N1_1.Lc X := by
    refine lt_of_le_of_ne (N1_1.Lc_nonneg X) fun h1 => hne ?_
    exact N10_9Fin.run_const h1.symm 0 1
  have hlen : 0 < N1_1.Lc (X.part 0 (θ s)) := by rw [N1_1.Lc_part X hθ]; exact mul_pos hθ0 hLX
  have hB : ∀ B : Curve, B.StrictPrefix (X.part 0 (θ s)) → ∃ t ∈ Ico 0 (θ s), B = X.part 0 t := by
    rintro _ ⟨⟨r, hr, rfl⟩, h1⟩
    refine ⟨θ s * r, ⟨mul_nonneg hθ.1 hr.1, ?_⟩, N1_1.part_part X hθ hr⟩
    refine mul_lt_of_lt_one_right hθ0 (lt_of_le_of_ne hr.2 fun h2 => h1 ?_)
    rw [h2, N1_1.part_zero_one]
  refine ⟨hu, ?_, ?_, ?_, ?_, fun B hB' => ?_⟩
  · refine prefix_of_strict hlen fun r hr => ?_
    obtain ⟨t, ht, h1⟩ := hB _ (strict_part hlen hr)
    rw [h1]
    exact split_prefix hsp.symm ⟨t, ⟨ht.1, ht.2.le.trans hθ.2⟩, rfl⟩ (hav t ht)
  · rw [N60_4Fin.part_start]
    show X.start ∈ _
    rw [h0]; simpa using N17_2Far.pt_real_mem 0
  · rw [hco]; exact ⟨_, hc.mem, Fq⟩
  · rintro ⟨x, ⟨hx, hxB⟩, hxU⟩
    rw [hco] at hxU
    have hW : (c.part 0 s).atPoint q ⊆ half := fun y hy => (atPoint_sub hy).1
    have hcl : closure ((c.part 0 s).atPoint q) ⊆ closure half := closure_mono hW
    obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn (L.cont.mono hcl)).isClosed hxU
    rw [trace_past X hθ, L.past_eq hsI, ← trace_past c hsI] at hxB
    have h1 : y ∉ (c.part 0 s).trace := fun h => hxB (Or.inr ⟨y, h, rfl⟩)
    by_cases h2 : y ∈ half
    · have h3 := L.hf h2
      rw [N36_2Fin.isOpen_half.frontier_eq] at hx; exact hx.2 h3
    · exact hc.no ⟨y, ⟨by rw [N36_2Fin.isOpen_half.frontier_eq]; exact ⟨hcl hy, h2⟩, h1⟩, hy⟩
  · obtain ⟨t, ht, rfl⟩ := hB B hB'
    obtain ⟨h1, h2⟩ := (av_iff hu (hav t ht).2.1).1 (hav t ht)
    exact ⟨e, ⟨he, h1⟩, h2⟩

end Lay

/-- **Two cuts of one branch agree.** -/
theorem cut_same {c A A' : Curve} (h : Cut c A q) (h' : Cut c A' q) : A = A' := by
  have key : ∀ {A A' : Curve}, Cut c A q → Cut c A' q → A.Prefix A' := by
    intro A A' h h'
    refine prefix_of_strict h.len fun t ht => ?_
    obtain ⟨x, ⟨hx, hxB⟩, hxU⟩ := h.yes _ (strict_part h.len ht)
    have h1 : (A.part 0 t).Prefix A := (strict_part h.len ht).1
    exact h'.before hx (StrongMarkov.prefix_trans h1 h.pre) ((av_iff h.hq fun h2 => h.off (N49_3Fin.trace_prefix h1 h2)).2 ⟨hxB, hxU⟩)
  exact N51_1Fin.Tre.prefix_antisymm h.len (key h h') (key h' h)

end IGBlueprint.Lib.N64_2Fin
