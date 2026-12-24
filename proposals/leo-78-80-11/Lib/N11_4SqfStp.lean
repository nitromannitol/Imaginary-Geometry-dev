import IGBlueprint.Lib.N11_4Sqb
import IGBlueprint.Lib.N14_1Det

/-! # Node 11.4, the middle of a walk, `RecStep`: the accesses of the shut chord in the old chord

`Dn d d' S R`: off `S` each access `v` of the new chord `d'` is an access `x` of the old chord `d`, with the same picture, the same side and the same reading
(`R x v`); intervals go to sets which contain intervals. `Dn.step`: a shut gate gives such a relation off the gate; `Dn.trans`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqb

structure Dn (d d' : ChordData) (S : Set Sph) (R : ℝ → ℝ → Prop) : Prop where
  pair : ∀ x v, R x v → x ≠ 0 ∧ v ≠ 0 ∧ d.f (realPt x) = d'.f (realPt v) ∧ ∃ s : Side, x ∈ s.ray ∧ v ∈ s.ray ∧ d.w.cum s |x| = d'.w.cum s |v|
  ex : ∀ v, v ≠ 0 → d'.f (realPt v) ∉ S → ∃ x, R x v
  inj : ∀ x v v', R x v → R x v' → v = v'
  iv : ∀ a b, a < b → (0 : ℝ) ∉ Icc a b → (∀ v ∈ Icc a b, d'.f (realPt v) ∉ S) → ∃ a' b', a' < b' ∧ ∀ x ∈ Icc a' b', ∃ v ∈ Icc a b, R x v

theorem Dn.trans {d d' d'' : ChordData} {S S' : Set Sph} {R R' : ℝ → ℝ → Prop} (h : Dn d d' S R) (h' : Dn d' d'' S' R') :
    Dn d d'' (S ∪ S') fun x v => ∃ y, R x y ∧ R' y v where
  pair := by
    rintro x v ⟨y, k, k'⟩
    obtain ⟨h1, h2, h3, s, h4, h5, h6⟩ := h.pair x y k
    obtain ⟨h1', h2', h3', s', h4', h5', h6'⟩ := h'.pair y v k'
    obtain rfl : s = s' := N8_1Fin.mem_ray_unique h5 h4'
    exact ⟨h1, h2', h3.trans h3', s, h4, h5', h6.trans h6'⟩
  ex := by
    intro v h0 hv
    obtain ⟨y, hy⟩ := h'.ex v h0 fun k => hv (.inr k)
    obtain ⟨h1, -, h3, -⟩ := h'.pair y v hy
    obtain ⟨x, hx⟩ := h.ex y h1 fun k => hv (.inl (h3 ▸ k))
    exact ⟨x, y, hx, hy⟩
  inj := by
    rintro x v v' ⟨y, k, k'⟩ ⟨z, l, l'⟩
    obtain rfl := h.inj x y z k l
    exact h'.inj y v v' k' l'
  iv := by
    intro a b hab h0 hS
    obtain ⟨a', b', h1, h2⟩ := h'.iv a b hab h0 fun v hv k => hS v hv (.inr k)
    obtain ⟨a'', b'', h3, h4⟩ := h.iv a' b' h1 (fun k => by
      obtain ⟨v, -, hv⟩ := h2 0 k
      exact (h'.pair _ _ hv).1 rfl) fun y hy k => by
      obtain ⟨v, hv, r⟩ := h2 y hy
      exact hS v hv (.inl ((h'.pair _ _ r).2.2.1 ▸ k))
    refine ⟨a'', b'', h3, fun x hx => ?_⟩
    obtain ⟨y, hy, r⟩ := h4 x hx
    obtain ⟨v, hv, r'⟩ := h2 y hy
    exact ⟨v, hv, y, r, r'⟩

/-! ### One shut gate -/

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1}

/-- What is used of the shut gate, for both values of `far`. -/
structure Stp (g : ℂ → Sph) (E : Comparison 1) : Prop where
  good : ∀ t, (E.A t).d.good
  cont : ContinuousOn g long
  inj : InjOn g long
  inside : ∀ p ∈ long, p.im ∈ Ioo 0 1 → g p ∈ E.before.d.region
  rails : ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → g p ∉ E.before.d.region
  lau : E.before.d.launch ∉ g '' long
  cc : ∀ t, ContinuousOn (E.A t).core (closure half)
  ci : ∀ t, InjOn (E.A t).core (closure half)
  cm : ∀ t, MapsTo (E.A t).core half half
  img : ∀ t, (E.A t).d.f '' ((E.A t).core '' half) = frontOf E.before.d.region g
  same : EqOn (E.before.d.f ∘ E.before.core) (E.alt.d.f ∘ E.alt.core) (closure half)
  read : ∀ z ∈ closure half \ half, E.before.d.f (E.before.core z) ∉ g '' long → E.before.d.sameReading E.alt.d (E.before.core z) (E.alt.core z)
  zero : ∀ t, (E.A t).core (pt 0) = pt 0
  one : ∀ z ∈ rect, g z ∈ frontOf E.before.d.region g → z.re < 0
  region : E.alt.d.region = frontOf E.before.d.region g ∪ g '' rect

theorem stp (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) : Stp g E := by
  obtain ⟨-, -, ⟨s1, s2, -⟩, hP, -, -⟩ := hv
  have hh : ∀ t, (E.A t).common ⊆ half := fun t => by
    obtain ⟨-, -, -, -, -, ⟨a, -, e⟩, -⟩ := hP t
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨fun t => (hP t).1, hs.cuts.cont, hs.cuts.inj, hs.cuts.inside, hs.cuts.rails, hs.cuts.launch, fun t => ?_, fun t => ?_, fun t z hz => hh t ⟨z, hz, rfl⟩,
    hs.front, s1, fun z hz hn => s2 z hz fun hw => hn ?_, fun t => ?_, fun z hz h => ?_, hs.region⟩
  · obtain ⟨-, -, -, -, ⟨⟨⟨-, h1⟩, -⟩, -⟩, -⟩ := hP t
    exact h1
  · obtain ⟨-, -, -, -, ⟨-, h1⟩, -⟩ := hP t
    exact h1
  · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hw
    have e2 : E.before.d.f (E.before.core z) = g p := by
      rw [← e]
      have := hs.place false hp.1
      rw [← this, Subsingleton.elim i 0]; rfl
    exact ⟨p, trans_sub_long hp, e2.symm⟩
  · obtain ⟨-, -, -, -, ⟨⟨-, h1, -⟩, -⟩, -⟩ := hP t
    exact h1
  · obtain ⟨h1, -, h3, -, -, -, h7⟩ := hP false
    rw [← hs.front false] at h
    obtain ⟨c, hc, e⟩ := h
    have hz' : z ∈ withRails := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
    have e2 := hs.place false hz'
    have e3 : c = (E.A false).gate 0 z := h1.2.1.1.2.2.1.injOn (hh false hc) ((h3 0).2.2.1 hz) (e.trans e2.symm)
    exact (h7 0 z hz).1 (e3 ▸ hc)

namespace Stp

theorem longK : IsCompact long := by
  have e : long = Icc (-4 : ℝ) 4 ×ℂ Icc 0 1 := by ext z; exact and_congr_left fun _ => abs_le
  rw [e]; exact isCompact_Icc.reProdIm isCompact_Icc

theorem closedL (S : Stp g E) : IsClosed (g '' long) := (longK.image_of_continuousOn S.cont).isClosed

theorem cmc (S : Stp g E) (t : Bool) : MapsTo (E.A t).core (closure half) (closure half) := fun z hz =>
  (closure_mono (image_subset_iff.2 (S.cm t)) : closure ((E.A t).core '' half) ⊆ closure half) ((S.cc t).image_closure ⟨z, hz, rfl⟩)

theorem real_cl (v : ℝ) : realPt v ∈ closure half := N9_8.realPt_mem_closure_half v

theorem real_not (v : ℝ) : realPt v ∉ half := by
  rintro ⟨z, hz, e⟩
  have : z = (v : ℂ) := OnePoint.coe_injective e
  rw [this] at hz
  exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (v : ℂ).im from hz))

/-- Near an access off the gate the new chord is before the gate. -/
theorem near (S : Stp g E) {p : Sph} (hp : p ∈ closure half) (h : E.alt.d.f p ∉ g '' long) : ∀ᶠ z in 𝓝[half] p, z ∈ E.alt.core '' half := by
  have h1 : (E.alt.d.f ⁻¹' (g '' long)ᶜ) ∈ 𝓝[half] p :=
    (((S.good true).2.1.2 p hp).mono subset_closure).preimage_mem_nhdsWithin (S.closedL.isOpen_compl.mem_nhds h)
  filter_upwards [h1, self_mem_nhdsWithin] with z hz hzh
  have h2 : E.alt.d.f z ∈ E.alt.d.region := ⟨z, hzh, rfl⟩
  rw [S.region] at h2
  rcases h2 with h2 | h2
  · rw [← S.img true] at h2
    obtain ⟨c, hc, e⟩ := h2
    obtain ⟨c', hc', rfl⟩ := hc
    rw [← (S.good true).2.1.1.2.2.1.injOn (S.cm true hc') hzh e]
    exact ⟨c', hc', rfl⟩
  · exact absurd (image_mono rect_sub_long h2) hz

theorem down (S : Stp g E) {p : Sph} (hp : p ∈ closure half) (h : E.alt.d.f p ∉ g '' long) : ∃ w ∈ closure half, E.alt.core w = p := by
  have hne : (𝓝[half] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  have h1 : p ∈ closure (E.alt.core '' half) := mem_closure_iff_frequently.2 ((S.near hp h).frequently.filter_mono nhdsWithin_le_nhds)
  have h2 : closure (E.alt.core '' half) ⊆ E.alt.core '' closure half :=
    closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn (S.cc true)).isClosed
  obtain ⟨w, hw, e⟩ := h2 h1
  exact ⟨w, hw, e⟩

/-- The relation of the accesses. -/
def rel (g : ℂ → Sph) (E : Comparison 1) (x v : ℝ) : Prop :=
  x ≠ 0 ∧ v ≠ 0 ∧ E.alt.d.f (realPt v) ∉ g '' long ∧ ∃ w ∈ closure half, E.before.core w = realPt x ∧ E.alt.core w = realPt v

theorem reads (S : Stp g E) {v : ℝ} (h0 : v ≠ 0) {w : Sph} (hw : w ∈ closure half) (e : E.alt.core w = realPt v) (h : E.alt.d.f (realPt v) ∉ g '' long) :
    ∃ x, x ≠ 0 ∧ E.before.core w = realPt x ∧ ∃ s : Side, x ∈ s.ray ∧ v ∈ s.ray ∧ E.before.d.w.cum s |x| = E.alt.d.w.cum s |v| := by
  have hn : w ∉ half := fun k => real_not v (e ▸ S.cm true k)
  have hs : E.before.d.f (E.before.core w) = E.alt.d.f (realPt v) := by rw [← e]; exact S.same hw
  rcases S.read w ⟨hw, hn⟩ (by rw [hs]; exact h) with ⟨-, k⟩ | ⟨-, k⟩ | ⟨s, x, hx, y, hy, e1, e2, e3⟩
  · exact absurd (e.symm.trans k) (OnePoint.coe_ne_infty _)
  · exact absurd (N7_3Fin.realPt_inj ((e.symm.trans k).trans N7_3Fin.realPt_zero.symm)) h0
  · obtain rfl : v = y := N7_3Fin.realPt_inj (e.symm.trans e2)
    refine ⟨x, ?_, e1, s, hx, hy, e3⟩
    rintro rfl
    simp [Side.ray] at hx

theorem dn (S : Stp g E) : Dn E.before.d E.alt.d (g '' long) (rel g E) where
  pair := by
    rintro x v ⟨h1, h2, h3, w, hw, e1, e2⟩
    obtain ⟨x', -, e3, s, h4⟩ := S.reads h2 hw e2 h3
    obtain rfl : x = x' := N7_3Fin.realPt_inj (e1.symm.trans e3)
    refine ⟨h1, h2, ?_, s, h4⟩
    rw [← e1, ← e2]; exact S.same hw
  ex := by
    intro v h0 hv
    obtain ⟨w, hw, e⟩ := S.down (real_cl v) hv
    obtain ⟨x, hx, e1, -⟩ := S.reads h0 hw e hv
    exact ⟨x, hx, h0, hv, w, hw, e1, e⟩
  inj := by
    rintro x v v' ⟨-, -, -, w, hw, e1, e2⟩ ⟨-, -, -, w', hw', e1', e2'⟩
    obtain rfl : w = w' := S.ci false hw hw' (e1.trans e1'.symm)
    exact N7_3Fin.realPt_inj (e2.symm.trans e2')
  iv := by
    intro a b hab h0 hS
    let ψ : Sph → Sph := InverseOn E.alt.core (closure half)
    have hψ : ContinuousOn ψ (E.alt.core '' closure half) := N14_1.continuousOn_inverseOn isClosed_closure.isCompact (S.cc true) (S.ci true)
    have mem : ∀ v ∈ Icc a b, realPt v ∈ E.alt.core '' closure half := fun v hv => by
      obtain ⟨w, hw, e⟩ := S.down (real_cl v) (hS v hv)
      exact ⟨w, hw, e⟩
    have sp : ∀ v ∈ Icc a b, ψ (realPt v) ∈ closure half ∧ E.alt.core (ψ (realPt v)) = realPt v := fun v hv => N14_1.inverseOn_spec (mem v hv)
    have rc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have cF : ContinuousOn (fun v => E.before.core (ψ (realPt v))) (Icc a b) :=
      (S.cc false).comp (hψ.comp rc.continuousOn mem) fun v hv => (sp v hv).1
    have nz : ∀ v ∈ Icc a b, v ≠ 0 := fun v hv k => h0 (k ▸ hv)
    have rd : ∀ v ∈ Icc a b, ∃ x, x ≠ 0 ∧ E.before.core (ψ (realPt v)) = realPt x := fun v hv => by
      obtain ⟨x, hx, e, -⟩ := S.reads (nz v hv) (sp v hv).1 (sp v hv).2 (hS v hv)
      exact ⟨x, hx, e⟩
    have ne : ∀ v ∈ Icc a b, E.before.core (ψ (realPt v)) ≠ pole := fun v hv k => by
      obtain ⟨x, -, e⟩ := rd v hv
      exact OnePoint.coe_ne_infty _ (e.symm.trans k)
    let u : ℝ → ℝ := fun v => (value (E.before.core (ψ (realPt v)))).re
    have eu : ∀ v ∈ Icc a b, E.before.core (ψ (realPt v)) = realPt (u v) ∧ u v ≠ 0 := fun v hv => by
      obtain ⟨x, hx, e⟩ := rd v hv
      have : u v = x := by show (value _).re = x; rw [e]; rfl
      rw [this]; exact ⟨e, hx⟩
    have cu : ContinuousOn u (Icc a b) := fun v hv =>
      Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (ContinuousAt.comp_continuousWithinAt (f := fun v => E.before.core (ψ (realPt v))) (N4_5.continuousAt_value (ne v hv)) (cF v hv))
    have iu : InjOn u (Icc a b) := fun v hv v' hv' e => by
      have h1 : E.before.core (ψ (realPt v)) = E.before.core (ψ (realPt v')) := by rw [(eu v hv).1, (eu v' hv').1, e]
      have h2 := S.ci false (sp v hv).1 (sp v' hv').1 h1
      have h3 := (sp v hv).2
      rw [h2, (sp v' hv').2] at h3
      exact (N7_3Fin.realPt_inj h3).symm
    have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
    have hne : u a ≠ u b := fun k => hab.ne (iu ha hb k)
    have fin : ∀ x ∈ uIcc (u a) (u b), ∃ v ∈ Icc a b, rel g E x v := fun x hx => by
      have := intermediate_value_uIcc (a := a) (b := b) (f := u) (by rwa [uIcc_of_le hab.le]) hx
      rw [uIcc_of_le hab.le] at this
      obtain ⟨v, hv, rfl⟩ := this
      exact ⟨v, hv, (eu v hv).2, nz v hv, hS v hv, _, (sp v hv).1, (eu v hv).1, (sp v hv).2⟩
    exact ⟨min (u a) (u b), max (u a) (u b), min_lt_max.2 hne, fin⟩

end Stp
end IGBlueprint.Lib.N11_4Sqf
