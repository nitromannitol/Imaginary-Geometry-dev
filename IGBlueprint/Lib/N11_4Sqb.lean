import IGBlueprint.Lib.N11_4SqbPln
import IGBlueprint.Lib.N11_4FitChart

/-! # Node 11.4, the middle of a walk: `NextStep`

After the gate `g` has been shut, a second gate `g'` before it still cuts, with the same readings on its rails, and in the same order to the others. The core chart
carries accesses and readings from the old chord to the new one; the plane topology is `mid_front`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

variable {far far' : Bool} {N : ℕ} {B δ δ' : ℝ} {g g' : ℂ → Sph} {E : Comparison 1}

/-- What `NextStep` uses of the shut gate. -/
structure Sit (δ : ℝ) (g : ℂ → Sph) (E : Comparison 1) : Prop where
  good : ∀ t, (E.A t).d.good
  cuts : Cuts false δ E.before.d g
  core : ∀ t, ContinuousOn (E.A t).core (closure half) ∧ MapsTo (E.A t).core half half
  img : E.before.d.f '' (E.before.core '' half) = frontOf E.before.d.region g
  same : EqOn (E.before.d.f ∘ E.before.core) (E.alt.d.f ∘ E.alt.core) (closure half)
  read : ∀ z ∈ closure half \ half, E.before.d.f (E.before.core z) ∉ g '' long → E.before.d.sameReading E.alt.d (E.before.core z) (E.alt.core z)
  zero : ∀ t, (E.A t).core (pt 0) = pt 0
  far : ∀ t, (E.A t).core pole = pole
  one : ∀ z ∈ rect, g z ∈ frontOf E.before.d.region g → z.re < 0
  sub : frontOf E.before.d.region g ⊆ E.alt.d.region
  le : E.alt.d.region ⊆ E.before.d.region

theorem sit (hv : Comparison.validW E N B δ) (hs : Shut false δ g E) : Sit δ g E := by
  obtain ⟨-, -, ⟨s1, s2, -⟩, hP, -, -⟩ := hv
  have hh : ∀ t, (E.A t).common ⊆ half := fun t => by
    obtain ⟨-, -, -, -, -, ⟨a, -, e⟩, -⟩ := hP t
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hsub : frontOf E.before.d.region g ⊆ E.before.d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨fun t => (hP t).1, hs.cuts, fun t => ?_, hs.front false, s1, fun z hz hn => s2 z hz fun hw => hn ?_, fun t => ?_, fun t => ?_, fun z hz h => ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, ⟨⟨⟨-, h1⟩, -⟩, -⟩, -⟩ := hP t
    exact ⟨h1, fun z hz => hh t ⟨z, hz, rfl⟩⟩
  · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hw
    have e2 : E.before.d.f (E.before.core z) = g p := by
      rw [← e]
      have := hs.place false hp.1
      rw [← this, Subsingleton.elim i 0]; rfl
    exact ⟨p, trans_sub_long hp, e2.symm⟩
  · obtain ⟨-, -, -, -, ⟨⟨-, h1, -⟩, -⟩, -⟩ := hP t
    exact h1
  · cases t
    · exact (hs.goal rfl).1
    · exact (hs.goal rfl).2
  · obtain ⟨h1, -, h3, -, -, -, h7⟩ := hP false
    rw [← hs.front false] at h
    obtain ⟨c, hc, e⟩ := h
    have hz' : z ∈ withRails := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
    have e2 := hs.place false hz'
    have e3 : c = (E.A false).gate 0 z := h1.2.1.1.2.2.1.injOn (hh false hc) ((h3 0).2.2.1 hz) (e.trans e2.symm)
    exact (h7 0 z hz).1 (e3 ▸ hc)
  · rw [hs.region]; exact subset_union_left
  · rw [hs.region]
    refine union_subset hsub ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hs.cuts.inside z (rect_sub_long hz) hz.2

namespace Sit

theorem open_ (S : Sit δ g E) : IsOpen E.before.d.region := (S.good false).2.1.1.2.1.1

/-- What lies before the first gate and before the second one, lies before the second one in the new domain. -/
theorem front (S : Sit δ g E) (c' : Cuts far' δ' E.before.d g') (a : Apart E.before.d g g') :
    frontOf E.before.d.region g ∩ frontOf E.before.d.region g' ⊆ frontOf E.alt.d.region g' :=
  mid_front S.open_ (S.good false).2.2 S.cuts c' a S.one S.sub

theorem core_tendsto (S : Sit δ g E) (t : Bool) {u : Sph} (hu : u ∈ closure half) (h : (E.A t).core u = u) :
    Tendsto (E.A t).core (𝓝[half] u) (𝓝[half] u) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using (S.core t).2 hz⟩
  have h1 := ((S.core t).1 u hu).mono_left (nhdsWithin_mono _ subset_closure)
  rwa [h] at h1

/-- An access which the core keeps: if it lies before both gates, it lies before the second one in the new domain. -/
theorem carry (S : Sit δ g E) (c' : Cuts far' δ' E.before.d g') (a : Apart E.before.d g g') {u : Sph} (hu : u ∈ closure half)
    (hc : ∀ t, (E.A t).core u = u) (n : E.before.d.f u ∉ g '' long) (n' : E.before.d.f u ∉ g' '' long)
    (h : u ∈ closure (half ∩ E.before.d.f ⁻¹' frontOf E.before.d.region g)) (h' : u ∈ closure (half ∩ E.before.d.f ⁻¹' frontOf E.before.d.region g')) :
    u ∈ closure (half ∩ E.alt.d.f ⁻¹' frontOf E.alt.d.region g') := by
  have hne : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have k := (S.core_tendsto false hu (hc false)).eventually
    ((near_all (S.good false) S.cuts.cont hu n h).and (near_all (S.good false) c'.cont hu n' h'))
  refine mem_closure_of_tendsto ((S.core_tendsto true hu (hc true)).mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [k, self_mem_nhdsWithin] with z hz hzh
  refine ⟨(S.core true).2 hzh, ?_⟩
  have e : E.alt.d.f (E.alt.core z) = E.before.d.f (E.before.core z) := (S.same (subset_closure hzh)).symm
  show E.alt.d.f (E.alt.core z) ∈ frontOf E.alt.d.region g'
  rw [e]
  exact S.front c' a hz

/-- The converse. -/
theorem carry_back (S : Sit δ g E) (hc' : ContinuousOn g' long) {u : Sph} (hu : u ∈ closure half) (hc : ∀ t, (E.A t).core u = u)
    (n : E.alt.d.f u ∉ g' '' long) (h : u ∈ closure (half ∩ E.alt.d.f ⁻¹' frontOf E.alt.d.region g')) :
    u ∈ closure (half ∩ E.before.d.f ⁻¹' frontOf E.before.d.region g') := by
  have hne : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have k := (S.core_tendsto true hu (hc true)).eventually (near_all (S.good true) hc' hu n h)
  refine mem_closure_of_tendsto ((S.core_tendsto false hu (hc false)).mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [k, self_mem_nhdsWithin] with z hz hzh
  refine ⟨(S.core false).2 hzh, ?_⟩
  have e : E.before.d.f (E.before.core z) = E.alt.d.f (E.alt.core z) := S.same (subset_closure hzh)
  show E.before.d.f (E.before.core z) ∈ frontOf E.before.d.region g'
  rw [e]
  exact front_mono S.le hz

/-- **The readings on the rails of the second gate.** -/
theorem reading (S : Sit δ g E) (c' : Cuts far' δ' E.before.d g') (a : Apart E.before.d g g') {G G' : Gate} (h : LiftOf E.before.d g' G)
    (h' : LiftOf E.alt.d g' G') {q : ℂ} (hq : q ∈ withRails \ rect) : E.before.d.sameReading E.alt.d (G q) (G' q) := by
  have hr : rect ⊆ withRails := fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩
  have i₀ := (S.good false).2.1.1.2.2.1.injOn
  have i₁ := (S.good true).2.1.1.2.2.1.injOn
  have ex : ∀ p : ℂ, ∃ z : Sph, p ∈ rect → z ∈ half ∧ E.before.core z = G p := fun p => by
    by_cases hp : p ∈ rect
    · have h1 := strip_front c' a ⟨p, ⟨hp.1.le, hp.2⟩, rfl⟩
      rw [← S.img] at h1
      obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1
      exact ⟨z, fun _ => ⟨hz, i₀ ((S.core false).2 hz) (h.maps hp) (e.trans (h.pic (hr hp)).symm)⟩⟩
    · exact ⟨pole, fun h => absurd h hp⟩
  choose Z hZ using ex
  have e₁ : ∀ p ∈ rect, E.alt.core (Z p) = G' p := fun p hp => by
    refine i₁ ((S.core true).2 (hZ p hp).1) (h'.maps hp) ?_
    have h1 : E.before.d.f (E.before.core (Z p)) = E.alt.d.f (E.alt.core (Z p)) := S.same (subset_closure (hZ p hp).1)
    rw [(hZ p hp).2] at h1
    exact h1.symm.trans ((h.pic (hr hp)).trans (h'.pic (hr hp)).symm)
  have hne : (𝓝[rect] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (withRails_closure hq.1)
  set F := Ultrafilter.of (𝓝[rect] q) with hF
  have hle : (F : Filter ℂ) ≤ 𝓝[rect] q := Ultrafilter.of_le _
  have hin : ∀ᶠ p in (F : Filter ℂ), p ∈ rect := hle self_mem_nhdsWithin
  obtain ⟨z, hz, hlim⟩ := isClosed_closure.isCompact (s := closure half) |>.ultrafilter_le_nhds (F.map Z)
    (le_principal_iff.2 (by
      show ∀ᶠ p in (F : Filter ℂ), Z p ∈ closure half
      filter_upwards [hin] with p hp using subset_closure (hZ p hp).1))
  have hT : Tendsto Z F (𝓝[closure half] z) := tendsto_nhdsWithin_iff.2 ⟨hlim, by
    filter_upwards [hin] with p hp using subset_closure (hZ p hp).1⟩
  have c₀ : E.before.core z = G q := by
    refine tendsto_nhds_unique (((S.core false).1 z hz).tendsto.comp hT)
      ((((h.cont q hq.1).mono hr).tendsto.mono_left hle).congr' ?_)
    filter_upwards [hin] with p hp using (hZ p hp).2.symm
  have c₁ : E.alt.core z = G' q := by
    refine tendsto_nhds_unique (((S.core true).1 z hz).tendsto.comp hT)
      ((((h'.cont q hq.1).mono hr).tendsto.mono_left hle).congr' ?_)
    filter_upwards [hin] with p hp using (e₁ p hp).symm
  have p₀ : E.before.d.f (E.before.core z) = g' q := by rw [c₀]; exact h.pic hq.1
  have hzn : z ∉ half := fun hzh => c'.rails q (withRails_sub_long hq.1) (not_rect hq) (p₀ ▸ ⟨_, (S.core false).2 hzh, rfl⟩)
  have := S.read z ⟨hz, hzn⟩ (by
    rw [p₀]; exact fun hm => disjoint_left.1 a.disj hm ⟨q, withRails_sub_long hq.1, rfl⟩)
  rwa [c₀, c₁] at this

end Sit

theorem pole_cl : pole ∈ closure half := N4_5.pole_mem_closure_half
theorem zero_cl : pt 0 ∈ closure half := N11_4.zero_mem_closure_half

/-- **S2.** -/
theorem nextStep : NextStep := by
  intro N B δ g E _ hv hs far g' c' a
  have S := sit hv hs
  have gl : E.alt.d.goal = E.before.d.goal := by
    have h := S.same pole_cl
    show E.alt.d.f pole = E.before.d.f pole
    have h2 : E.before.d.f (E.before.core pole) = E.alt.d.f (E.alt.core pole) := h
    rw [show E.before.core pole = pole from S.far false, show E.alt.core pole = pole from S.far true] at h2
    exact h2.symm
  have ln : E.alt.d.launch ∉ g' '' long := by rw [hs.launch]; exact c'.launch
  have gn : E.alt.d.goal ∉ g' '' long := by rw [gl]; exact c'.goal
  refine ⟨⟨c'.cont, c'.inj, fun p hp hi => ?_, fun p hp hi h => c'.rails p hp hi (S.le h), fun v hv => ?_, ln, gn, c'.conf, ?_, ?_⟩,
    fun G G' h h' q hq => S.reading c' a h h' hq, fun far'' g'' c'' a'' b => ⟨b.disj, ?_, ?_⟩⟩
  · exact S.sub (strip_front c' a ⟨p, ⟨hp.1, hi⟩, rfl⟩)
  · by_cases h0 : v = 0
    · subst h0; exact ln
    · rcases hs.marks v hv h0 with e | ⟨u, hu, -, e⟩
      · rw [e]
        exact fun hm => disjoint_left.1 a.disj ⟨⟨4, 1/2⟩, ⟨by norm_num, by norm_num⟩, rfl⟩ hm
      · rw [e]; exact c'.marks u hu
  · exact S.carry c' a zero_cl S.zero S.cuts.launch c'.launch S.cuts.front c'.front
  · refine ⟨fun h => c'.side.1 (S.carry_back c'.cont pole_cl S.far gn h), fun h => ?_⟩
    exact S.carry c' a pole_cl S.far S.cuts.goal c'.goal (S.cuts.side.2 rfl) (c'.side.2 h)
  · exact S.front c' a ⟨a''.snd, b.snd⟩
  · exact S.front c'' a'' ⟨a.snd, b.fst⟩

end IGBlueprint.Lib.N11_4Sqb
