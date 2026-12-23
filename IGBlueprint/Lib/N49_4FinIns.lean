import IGBlueprint.Lib.N49_4FinBra
import IGBlueprint.Lib.N44_1FinSub
import IGBlueprint.Lib.N36_2FinBlo

/-!
# Node 49.4: the clock of the projection to the closing point

`Fil c a T`: the filling `a` collapses to the chord `c` with the clock `T`. `Fil.const`: the clock is the birth time of a cell during the whole
block of the cell. `Fil.only`: at no other time, since a seed visited at such a time lies in a cell born at the same time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N49_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono Sv Cell exists_cell isOpen_half sv_anti)
open IGBlueprint.Lib.N51_1Fin.Tre (Cut trace_past atPoint_sub atPoint_open)

local notation "I" => unitInterval

/-- The filling `a` collapses to the chord `c` with the clock `T`. -/
structure Fil (c a : Curve) (T : ℝ → ℝ) : Prop where
  chd : Chd c
  col : a.collapse half pole c T
  tr : a.trace = closure half
  once : ∀ t ∈ I, a.run t = pole → t = 1
  fil : a.fillsBefore half pole

theorem sv_sub {C : Set Sph} {x : Sph} : Sv C x ⊆ half \ C := by
  unfold Sv activeRegion
  split_ifs
  · exact empty_subset _
  · exact fun _ h => h.1

variable {c a : Curve} {T : ℝ → ℝ}

namespace Fil

theorem maps (h : Fil c a T) {s : ℝ} (hs : s ∈ I) : T s ∈ I := h.col.1.2.2 ▸ mem_image_of_mem T hs

theorem mono (h : Fil c a T) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) : T s ≤ T t := h.col.1.2.1 hs ht hst

theorem sv (h : Fil c a T) {s : ℝ} (hs : s ∈ I) : Sv (Past a s) pole = Sv (Past c (T s)) pole := by
  have := (h.col.2.2.2 s hs).1
  rwa [surv_eq a hs, surv_eq c (h.maps hs)] at this

theorem inj (h : Fil c a T) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : T s = T t ↔ Sv (Past a s) pole = Sv (Past a t) pole := by
  have := (h.col.2.2.2 s hs).2.2 t ht
  rwa [surv_eq a hs, surv_eq a ht] at this

/-- The curve is on the chord at the first time of each level. -/
theorem level (h : Fil c a T) {α β r : ℝ} (hα : α ∈ I) (hβ : β ∈ I) (hαβ : α ≤ β) (hr : r ∈ Ioc (T α) (T β)) :
    ∃ p ∈ Ioc α β, T p = r ∧ a.run p = c.run r := by
  have hsub : Icc α β ⊆ I := fun x hx => ⟨hα.1.trans hx.1, hx.2.trans hβ.2⟩
  have hcT : ContinuousOn T (Icc α β) := h.col.1.1.mono hsub
  have hS : IsCompact (Icc α β ∩ T ⁻¹' {r}) :=
    isCompact_Icc.of_isClosed_subset (hcT.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc hαβ hcT ⟨hr.1.le, hr.2⟩
  obtain ⟨p, ⟨hp, hpr⟩, hmin⟩ := hS.exists_isLeast ⟨x, hx, hxr⟩
  have hpr : T p = r := hpr
  have hp0 : α < p := lt_of_le_of_ne hp.1 fun e => by rw [← e] at hpr; exact absurd hr.1 (by rw [hpr]; exact lt_irrefl _)
  refine ⟨p, ⟨hp0, hp.2⟩, hpr, ?_⟩
  have := (h.col.2.2.2 p (hsub hp)).2.1 (by
    rintro ⟨s, hs, u, hu, h1, h2, h3⟩
    have h4 : T s = r := by
      refine le_antisymm (hpr ▸ h.mono hs (hsub hp) h1.le) ?_
      rw [h3, ← hpr]; exact h.mono (hsub hp) hu h2.le
    rcases le_or_gt α s with h5 | h5
    · exact absurd (hmin ⟨⟨h5, h1.le.trans hp.2⟩, h4⟩) (not_le.2 h1)
    · exact absurd (h.mono hs hα h5.le) (by rw [h4]; exact not_le.2 hr.1))
  rwa [hpr] at this

variable {q : ℂ} {t : ℝ} (h : Fil c a T) (ht : t ∈ Ico (0:ℝ) 1) (hc : Cut c (c.part 0 t) q) (hB : a.singleBlock ((c.part 0 t).atPoint q))

omit h ht hc in
theorem region_sub {V : Set Sph} (hB : a.singleBlock V) : a.inRegion V ⊆ Icc (a.firstIn V) (a.lastIn V) := hB.2.1 ▸ subset_closure

omit h ht hc in
theorem ends {V : Set Sph} (hV : IsOpen V) (hB : a.singleBlock V) : a.firstIn V ∈ I ∧ a.lastIn V ∈ I ∧ a.firstIn V < a.lastIn V := by
  have h1 := N36_2Fin.region_ends hB.1
  have h2 := N36_2Fin.region_lt hV hB.1
  exact ⟨⟨h1.1, h2.le.trans h1.2⟩, ⟨h1.1.trans h2.le, h1.2⟩, h2⟩

include h ht hc

/-- In the cell the clock is not before the birth. -/
theorem ge {u : ℝ} (hu : u ∈ a.inRegion ((c.part 0 t).atPoint q)) : t ≤ T u := by
  by_contra hn
  have h1 := h.chd.before ht hc ⟨(h.maps hu.1).1, not_le.1 hn⟩ hu.2
  rw [surv_eq c (h.maps hu.1), ← h.sv hu.1] at h1
  exact (sv_sub h1).2 ⟨u, ⟨hu.1.1, le_rfl⟩, rfl⟩

include hB

/-- The clock is constant on the block. -/
theorem flat : T (a.firstIn ((c.part 0 t).atPoint q)) = T (a.lastIn ((c.part 0 t).atPoint q)) := by
  set V := (c.part 0 t).atPoint q with hV
  obtain ⟨hα, hβ, hlt⟩ := ends atPoint_open hB
  set α := a.firstIn V
  set β := a.lastIn V
  have hsub : Icc α β ⊆ I := fun x hx => ⟨hα.1.trans hx.1, hx.2.trans hβ.2⟩
  have hge : ∀ u ∈ Icc α β, t ≤ T u := by
    intro u hu
    have h1 : u ∈ closure (a.inRegion V) := hB.2.1 ▸ hu
    have h2 : ContinuousWithinAt T (a.inRegion V) u := (h.col.1.1 u (hsub hu)).mono fun _ hx => hx.1
    have h3 := mem_closure_iff_nhdsWithin_neBot.1 h1
    exact isClosed_Ici.mem_of_tendsto h2
      (eventually_mem_nhdsWithin.mono fun x hx => h.ge ht hc hx)
  have hP : Past c (T β) = Past c (T α) := by
    refine Subset.antisymm ?_ (past_mono c (h.mono hα hβ hlt.le))
    rintro _ ⟨r, hr, rfl⟩
    rcases le_or_gt r (T α) with h1 | h1
    · exact ⟨r, ⟨hr.1, h1⟩, rfl⟩
    · obtain ⟨p, hp, -, e⟩ := h.level hα hβ hlt.le ⟨h1, hr.2⟩
      have h2 : a.run p ∈ closure V := by
        have h3 : p ∈ closure (a.inRegion V) := hB.2.1 ▸ Ioc_subset_Icc_self hp
        exact map_mem_closure (N17_2Window.continuous_run a) h3 fun x hx => hx.2
      have hrI : r ∈ I := ⟨hr.1, hr.2.trans (h.maps hβ).2⟩
      have h4 : c.run r ∈ frontier V := by
        rw [atPoint_open.frontier_eq, ← e]
        exact ⟨h2, by rw [e]; exact fun h' => disjoint_left.1 (h.chd.miss ht hc) h' ⟨r, hrI, rfl⟩⟩
      have h5 := Chd.front hc h4
      rw [trace_past c (ico ht)] at h5
      exact past_mono c (hge α ⟨le_rfl, hlt.le⟩) h5
  rw [h.inj hα hβ, h.sv hα, h.sv hβ, hP]

/-- **During the block of the cell the clock is the birth time.** -/
theorem const {u : ℝ} (hu : u ∈ Icc (a.firstIn ((c.part 0 t).atPoint q)) (a.lastIn ((c.part 0 t).atPoint q))) : T u = t := by
  have hfl := h.flat ht hc hB
  have hreg := region_sub hB
  set V := (c.part 0 t).atPoint q with hV
  obtain ⟨hα, hβ, hlt⟩ := ends atPoint_open hB
  set α := a.firstIn V with hαd
  set β := a.lastIn V
  have huI : u ∈ I := ⟨hα.1.trans hu.1, hu.2.trans hβ.2⟩
  have e1 : T u = T α := le_antisymm (hfl ▸ h.mono huI hβ hu.2) (h.mono hα huI hu.1)
  rw [e1]
  obtain ⟨x, hx⟩ := hB.1
  have hge : t ≤ T α := by
    have := h.ge ht hc hx
    have h2 := hreg hx
    rwa [show T x = T α from le_antisymm (hfl ▸ h.mono hx.1 hβ h2.2) (h.mono hα hx.1 h2.1)] at this
  refine le_antisymm (not_lt.1 fun hn => ?_) hge
  -- a time at which the clock is `t`
  obtain ⟨s, hs, hst⟩ : t ∈ T '' I := by rw [h.col.1.2.2]; exact ico ht
  have hsα : s < α := by
    by_contra h'
    exact absurd (h.mono hα hs (not_lt.1 h')) (by rw [hst]; exact not_le.2 hn)
  have hs1 : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hsα.trans_le hα.2⟩
  have eS : Sv (Past a s) pole = Sv (Past c t) pole := by rw [h.sv hs, hst]
  have hoff : V ⊆ half \ (a.part 0 s).trace := fun y hy => ⟨(atPoint_sub hy).1, by
    rw [trace_past a hs]
    rintro ⟨r, hr, rfl⟩
    exact absurd (hreg ⟨⟨hr.1, hr.2.trans hs.2⟩, hy⟩).1 (not_le.2 (hr.2.trans_lt hsα))⟩
  set V' := connectedComponentIn (half \ (a.part 0 s).trace) (pt q) with hV'
  have hVV : V ⊆ V' := isPreconnected_connectedComponentIn.subset_connectedComponentIn hc.mem hoff
  have hne : V' ≠ a.survivor half pole s := fun e => by
    rw [surv_eq a hs, eS] at e
    exact h.chd.ne_pole ht hc hc.mem (e ▸ hVV hc.mem)
  have h1 := h.fil s hs1 V' ⟨pt q, hoff hc.mem, rfl⟩ hne
  have h2 : β ≤ a.lastIn V' := csSup_le hB.1 fun r hr => le_csSup ⟨1, fun _ h => h.1.2⟩ ⟨hr.1, hVV hr.2⟩
  set S := a.survivor half pole s with hS
  have eS' : S = Sv (Past a s) pole := surv_eq a hs
  -- the component at the pole is not visited before the block
  have h3 : S ⊆ half \ Past a α := fun y hy => ⟨by rw [eS'] at hy; exact (sv_sub hy).1, by
    rintro ⟨r, hr, rfl⟩
    have h4 : a.firstIn S ≤ r := csInf_le ⟨0, fun _ h => h.1.1⟩ ⟨⟨hr.1, hr.2.trans hα.2⟩, hy⟩
    linarith [hr.2]⟩
  have hpα : ∀ r < 1, pole ∉ Past a r := by
    rintro r hr ⟨x, hx, e⟩
    exact absurd (h.once x ⟨hx.1, hx.2.trans hr.le⟩ e) (hx.2.trans_lt hr).ne
  have hC := exists_cell (isClosed_past a s) pole_cl (hpα s hs1.2)
  have hC' := exists_cell (isClosed_past a α) pole_cl (hpα α (hlt.trans_le hβ.2))
  have e2 : Sv (Past a α) pole = Sv (Past a s) pole := by
    refine Subset.antisymm (sv_anti (isClosed_past a s) (isClosed_past a α) (past_mono a hsα.le) pole_cl) ?_
    obtain ⟨N, n1, n2, n3⟩ := hC'.near
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 hC.mem_closure N n1 n2
    rw [hC'.comp_eq (n3 ⟨hp, (sv_sub hp').1⟩)]
    exact hC.conn.subset_connectedComponentIn hp' (by rw [← eS']; exact h3)
  have e3 : T α = t := by rw [(h.inj hα hs).2 e2, hst]
  exact hn.ne' e3

/-- **At no other time the clock is the birth time.** -/
theorem only {z : ℕ → ℂ} (hd : a.denseVisits z) (hz : ∀ i, ∃ t' ∈ Ico (0:ℝ) 1, Cut c (c.part 0 t') (z i) ∧
    a.singleBlock ((c.part 0 t').atPoint (z i))) {s : ℝ} (hs : s ∈ I) (hst : T s = t) :
    s ∈ Icc (a.firstIn ((c.part 0 t).atPoint q)) (a.lastIn ((c.part 0 t).atPoint q)) := by
  have hcon := fun u => h.const ht hc hB (u := u)
  have hreg := region_sub hB
  obtain ⟨hα, hβ, hlt⟩ := ends atPoint_open hB
  set V := (c.part 0 t).atPoint q with hV
  set α := a.firstIn V
  set β := a.lastIn V
  -- a seed visited while the clock is `t` lies in the cell
  have key : ∀ i, T (a.firstTime {pt (z i)}) = t → a.firstTime {pt (z i)} ∈ Icc α β := by
    intro i hi
    obtain ⟨t', ht', hc', hB'⟩ := hz i
    have hu : a.firstTime {pt (z i)} ∈ a.inRegion ((c.part 0 t').atPoint (z i)) :=
      ⟨N37_3.firstTime_mem _ _, by rw [N44_1Fin.Cod.visit_run hd i]; exact hc'.mem⟩
    have e : t' = t := (h.const ht' hc' hB' (region_sub hB' hu)).symm.trans hi
    subst e
    rw [h.chd.born_cell (h.chd.born ht' hc') (h.chd.born ht hc)] at hu
    exact hreg hu
  constructor
  · by_contra hn
    obtain ⟨i, h1, h2⟩ := N44_1Fin.Cod.time_between hd.2 hs.1 (not_le.1 hn) hα.2
    have hi := N37_3.firstTime_mem a {pt (z i)}
    exact absurd (key i (le_antisymm (hcon α ⟨le_rfl, hlt.le⟩ ▸ h.mono hi hα h2.le) (hst ▸ h.mono hs hi h1.le))).1 (not_le.2 h2)
  · by_contra hn
    obtain ⟨i, h1, h2⟩ := N44_1Fin.Cod.time_between hd.2 hβ.1 (not_le.1 hn) hs.2
    have hi := N37_3.firstTime_mem a {pt (z i)}
    exact absurd (key i (le_antisymm (hst ▸ h.mono hi hs h2.le) (hcon β ⟨hlt.le, le_rfl⟩ ▸ h.mono hβ hi h1.le))).2 (not_le.2 h1)

end Fil

end IGBlueprint.Lib.N49_4Fin
