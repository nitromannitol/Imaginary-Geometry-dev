import IGBlueprint.Lib.N11_4TgcSid
import IGBlueprint.Lib.N11_4TgbSym
import IGBlueprint.Lib.N11_4MiddleDomain
import IGBlueprint.Lib.N11_4TrimWord
import IGBlueprint.Lib.N11_4TfrSid

/-! # A common access of two chords in a lane is on the same side of both (node 11.4)

`Lane` is the common lane of `N11_4TgbLan`. `LaneRoom` adds: the common set `K₀` hangs from the wall, and the tip lies in the window and off the strands.
`lane_side`: if the two regions agree in the window, a point of the line seen in the window is on the same side for both charts. `low_side`: the same for a point of `K₀`, wherever it lies. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tgb IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4BorelChart (region)

variable {a b : ChordData} {e₀ e₁ : End} {h₀ h₁ : ℝ} {K₀ : Set Sph} {K₁ : Side → Set Sph} {m n : Side → ℝ → Sph}

/-- What the side of an access needs besides the lane. -/
structure LaneRoom (a : ChordData) (e₀ e₁ : End) (h₀ h₁ : ℝ) (K₀ : Set Sph) (K₁ : Side → Set Sph) (m n : Side → ℝ → Sph) : Prop where
  hung : ∃ (ι : Type) (_ : Finite ι) (T : ι → Set Sph), (∀ i, Hangs (T i)) ∧ halfᶜ ∪ K₀ = halfᶜ ∪ ⋃ i, T i
  tip_in : a.launch ∈ e₀.near h₀ ∪ e₁.near h₁
  tip_off : ∀ t, a.launch ∉ laneSide K₁ m t
  tip_off' : ∀ t, a.launch ∉ laneSide K₁ n t

/-- The access of a chord determines the point of the line. -/
def Sees (a : ChordData) (p : Sph) (u : Sph) : Prop := ∀ v ∈ closure half, a.f v = p → v = u

/-- `Meets` the other way round. -/
theorem Meets.back (ha : a.good) {u v w : Sph} (hu : u ∈ closure half) (h : Meets a b u v) (k : Meets b a v w) : w = u := by
  have := near_ne hu
  have t1 : Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] u) (𝓝[half] v) := tendsto_nhdsWithin_iff.2 ⟨h.2, h.1.mono fun z hz => (inv_mem hz).1⟩
  refine tendsto_nhds_unique (k.2.comp t1) ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[half] u) (𝓝 u)).congr' ?_)
  filter_upwards [h.1, eventually_mem_nhdsWithin] with z hz hz'
  show z = InverseOn a.f half (b.f (InverseOn b.f half (a.f z)))
  rw [(inv_mem hz).2, inv_eq ha.2.1.1.2.2.1.injOn hz']

theorem near_open (e : End) (d : ℝ) : IsOpen (e.near d) := IGBlueprint.Lib.N11_4F.isOpen_endNear e d

theorem end_near (e : End) (d : ℝ) : e.turn (pt 0) ∈ e.near d := by
  show low (-d) (e.turn (e.turn (pt 0)))
  rw [show e.turn (e.turn (pt 0)) = pt 0 by
    cases e
    · rfl
    · show exchange (exchange (pt 0)) = pt 0
      rw [N17_2Ends.exchange_pt_zero, N7_1C.exchange_pole]]
  exact Or.inl rfl

theorem bdry_zero : pt 0 ∈ closure half \ half := ⟨zero_mem_closure_half, by rw [N11_4Rtw.zero_real]; exact N11_4Tfr.real_off 0⟩
theorem bdry_pole : pole ∈ closure half \ half := ⟨pole_mem_closure_half, N17_2Comp.pole_not_mem_half⟩
theorem bdry_real (x : ℝ) : realPt x ∈ closure half \ half := ⟨N7_3Fin.realPt_mem x, N11_4Tfr.real_off x⟩

/-- A partner at a point which only one point of the line sees. -/
theorem meets_end (ha : a.good) (hb : b.good) {O : Region} (hO : IsOpen O) (hr : a.region ∩ O = b.region ∩ O) {u : Sph} (hu : u ∈ closure half \ half)
    (hz : a.f u ∈ O) (hs : Sees b (a.f u) u) : Meets a b u u := by
  obtain ⟨v, hv, e, h⟩ := partner ha hb hO hr hu hz
  rwa [hs v hv.1 e] at h

theorem window_open (e₀ e₁ : End) (h₀ h₁ : ℝ) : IsOpen (e₀.near h₀ ∪ e₁.near h₁) := (near_open _ _).union (near_open _ _)

section
variable (L : Lane a b e₀ e₁ h₀ h₁ K₀ K₁ m n)
include L

/-- Near the tip a chord sees the common set only. -/
theorem tip_common {c : ChordData} {k : Side → ℝ → Sph} (C : LaneChord c e₀ e₁ K₀ K₁ k) (S : Strands K₀ K₁ (e₁.turn (pt 0)) k)
    (ho : ∀ t, c.launch ∉ laneSide K₁ k t) : ∀ᶠ x : ℝ in 𝓝 0, c.f (realPt x) ∈ K₀ := by
  have cl : ∀ t, IsClosed (laneSide K₁ k t) := fun t => ((isCompact_Icc.image_of_continuousOn (S.cont t)).union (L.compact₁ t)).isClosed
  have h1 : Tendsto (fun x : ℝ => c.f (realPt x)) (𝓝 0) (𝓝 c.launch) := by
    have h5 : Tendsto (fun x : ℝ => realPt x) (𝓝 0) (𝓝[closure half] (pt 0)) := tendsto_nhdsWithin_iff.2
      ⟨by rw [N11_4Rtw.zero_real]; exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0, Eventually.of_forall N7_3Fin.realPt_mem⟩
    exact (C.good.2.1.2 _ zero_mem_closure_half).tendsto.comp h5
  filter_upwards [h1 ((cl .left).isOpen_compl.mem_nhds (ho .left)), h1 ((cl .right).isOpen_compl.mem_nhds (ho .right))] with x hl hr
  rcases lt_trichotomy x 0 with h | h | h
  · refine (C.banks .left ⟨realPt x, ⟨x, by simpa [Side.ray, Side.sign] using h, rfl⟩, rfl⟩).resolve_right ?_
    cases departSide e₀ .left
    exacts [hl, hr]
  · rw [h, ← N11_4Rtw.zero_real]; exact C.launch
  · refine (C.banks .right ⟨realPt x, ⟨x, by simpa [Side.ray, Side.sign] using h, rfl⟩, rfl⟩).resolve_right ?_
    cases departSide e₀ .right
    exacts [hl, hr]

/-- The chart of the domain which the common set cuts out. -/
theorem out_chart (X : LaneRoom a e₀ e₁ h₀ h₁ K₀ K₁ m n) : ∃ (g : SphereMap) (U₀ : Region), Extended g half U₀ ∧ U₀ ⊆ half ∧ a.region ⊆ U₀ ∧ b.region ⊆ U₀ ∧
    Disjoint K₀ U₀ := by
  obtain ⟨ι, _, T, hT, e⟩ := X.hung
  obtain ⟨p, hp⟩ := L.meet
  have sub : ∀ {c : ChordData} {k : Side → ℝ → Sph}, LaneChord c e₀ e₁ K₀ K₁ k → c.region ⊆ (halfᶜ ∪ ⋃ i, T i)ᶜ := fun C q hq => by
    obtain ⟨z, -, h⟩ := C.region
    have := connectedComponentIn_subset _ _ (h ▸ hq)
    rw [← e]
    rintro (k | k)
    · exact k this.1
    · exact this.2 (Or.inl k)
  obtain ⟨z, hz, rfl⟩ := L.left.good.2.2 hp.1
  obtain ⟨g, hg⟩ := exists_hanging_chart T hT (u := z) (sub L.left hp.1)
  have conn : ∀ {c : ChordData}, c.good → IsPreconnected c.region := fun hc => hc.2.1.1.2.1.2.isPreconnected
  refine ⟨g, _, hg, fun q hq => ?_, (conn L.left.good).subset_connectedComponentIn hp.1 (sub L.left),
    (conn L.right.good).subset_connectedComponentIn hp.2 (sub L.right), disjoint_left.2 fun q hq hq' => ?_⟩
  · by_contra k; exact connectedComponentIn_subset _ _ hq (Or.inl k)
  · exact connectedComponentIn_subset _ _ hq' (e ▸ Or.inr hq)

/-- **The sides agree on the common set**, also outside the window. -/
theorem low_side (X : LaneRoom a e₀ e₁ h₀ h₁ K₀ K₁ m n) (hW : a.region ∩ (e₀.near h₀ ∪ e₁.near h₁) = b.region ∩ (e₀.near h₀ ∪ e₁.near h₁))
    (tA : Sees a a.launch (pt 0)) (tB : Sees b b.launch (pt 0)) (gA : Sees a a.goal pole) (gB : Sees b b.goal pole)
    {u v : ℝ} {s s' : Side} (hu : u ∈ s.ray) (hv : v ∈ s'.ray) (hK : a.f (realPt u) ∈ K₀) (hf : b.f (realPt v) = a.f (realPt u))
    (hm : Meets a b (realPt u) (realPt v)) (hw : Meets b a (realPt v) (realPt u)) : s = s' := by
  have ha := L.left.good
  have hb := L.right.good
  have op := window_open e₀ e₁ h₀ h₁
  have real_ne : ∀ x : ℝ, realPt x ≠ pole := fun x => OnePoint.coe_ne_infty _
  have nz : ∀ {x : ℝ} {s : Side}, x ∈ s.ray → realPt x ≠ pt 0 := fun {x s} hx k => by
    have h : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective (k.trans N11_4Rtw.zero_real))
    rw [h] at hx; simp [Side.ray] at hx
  have gab : a.goal = b.goal := L.left.goal.trans L.right.goal.symm
  obtain ⟨g, U₀, hg, hU, sa, sb, off⟩ := out_chart L X
  have hgz : a.goal ∈ e₀.near h₀ ∪ e₁.near h₁ := by rw [L.left.goal]; exact Or.inr (end_near _ _)
  have na := (tip_common L L.left L.strands X.tip_off).mono fun x hx => disjoint_left.1 off hx
  have nb := (tip_common L L.right L.strands' fun t => L.launch ▸ X.tip_off' t).mono fun x hx => disjoint_left.1 off hx
  have ga : ∀ x : ℝ, a.f (realPt x) ≠ a.f pole := fun x k => real_ne x (gA _ (N7_3Fin.realPt_mem x) k)
  have gb : ∀ x : ℝ, b.f (realPt x) ≠ b.f pole := fun x k => real_ne x (gB _ (N7_3Fin.realPt_mem x) k)
  have go : a.f pole ∉ U₀ := fun k => by
    have h1 : a.goal ∈ half := hU k
    rw [L.left.goal] at h1
    have h2 : e₁.turn (pt 0) = pt 0 ∨ e₁.turn (pt 0) = pole := by
      cases e₁
      exacts [Or.inl rfl, Or.inr N17_2Ends.exchange_pt_zero]
    rcases h2 with h2 | h2 <;> rw [h2] at h1
    exacts [bdry_zero.2 h1, bdry_pole.2 h1]
  have go' : b.f pole ∉ U₀ := by rw [show b.f pole = a.f pole from gab.symm]; exact go
  have t : Meets a b (pt 0) (pt 0) := meets_end ha hb op hW bdry_zero X.tip_in (by rw [show a.f (pt 0) = b.launch from L.launch]; exact tB)
  have t' : Meets b a (pt 0) (pt 0) := meets_end hb ha op hW.symm bdry_zero (by rw [show b.f (pt 0) = a.launch from L.launch.symm]; exact X.tip_in) (by rw [show b.f (pt 0) = a.launch from L.launch.symm]; exact tA)
  have p : Meets a b pole pole := meets_end ha hb op hW bdry_pole hgz (by rw [show a.f pole = b.goal from gab]; exact gB)
  have p' : Meets b a pole pole := meets_end hb ha op hW.symm bdry_pole (by rw [show b.f pole = a.goal from gab.symm]; exact hgz) (by rw [show b.f pole = a.goal from gab.symm]; exact gA)
  have h0 : a.f (realPt u) ≠ a.f (pt 0) := fun k => nz hu (tA _ (N7_3Fin.realPt_mem u) k)
  have h0' : b.f (realPt v) ≠ b.f (pt 0) := fun k => nz hv (tB _ (N7_3Fin.realPt_mem v) k)
  have ou : a.f (realPt u) ∉ U₀ := disjoint_left.1 off hK
  cases s <;> cases s'
  · rfl
  · have hu' : u < 0 := by simpa [Side.ray, Side.sign] using hu
    have hv' : 0 < v := by simpa [Side.ray, Side.sign] using hv
    exact (side_out hb ha hg hU sb sa t' p' nb na gb ga go' gab.symm hv' hu' hw (hf ▸ ou) h0').elim
  · have hu' : 0 < u := by simpa [Side.ray, Side.sign] using hu
    have hv' : v < 0 := by simpa [Side.ray, Side.sign] using hv
    exact (side_out ha hb hg hU sa sb t p na nb ga gb go gab hu' hv' hm ou h0).elim
  · rfl

/-- **The sides agree.** -/
theorem lane_side (X : LaneRoom a e₀ e₁ h₀ h₁ K₀ K₁ m n) (hW : a.region ∩ (e₀.near h₀ ∪ e₁.near h₁) = b.region ∩ (e₀.near h₀ ∪ e₁.near h₁))
    (tA : Sees a a.launch (pt 0)) (tB : Sees b b.launch (pt 0)) (gA : Sees a a.goal pole) (gB : Sees b b.goal pole)
    {u v : ℝ} {s s' : Side} (hu : u ∈ s.ray) (hv : v ∈ s'.ray) (hz : a.f (realPt u) ∈ e₀.near h₀ ∪ e₁.near h₁) (hf : b.f (realPt v) = a.f (realPt u))
    (hm : Meets a b (realPt u) (realPt v)) : s = s' := by
  have ha := L.left.good
  have hb := L.right.good
  have real_ne : ∀ x : ℝ, realPt x ≠ pole := fun x => OnePoint.coe_ne_infty _
  by_cases hK : a.f (realPt u) ∈ K₀
  · obtain ⟨w, -, -, hw⟩ := partner hb ha (window_open e₀ e₁ h₀ h₁) hW.symm (bdry_real v) (hf ▸ hz)
    rw [hm.back ha (N7_3Fin.realPt_mem u) hw] at hw
    exact low_side L X hW tA tB gA gB hu hv hK hf hm hw
  · by_contra hs
    have h1 := (L.left.banks s ⟨realPt u, ⟨u, hu, rfl⟩, rfl⟩).resolve_left hK
    have h2 := (L.right.banks s' ⟨realPt v, ⟨v, hv, rfl⟩, hf⟩).resolve_left hK
    have h3 : a.f (realPt u) ∈ laneSide K₁ m (departSide e₀ s') := by
      rcases h2 with h2 | h2
      · exact Or.inl ((L.same _).symm.subset ⟨h2, hz⟩).1
      · exact Or.inr h2
    have h4 : a.f (realPt u) = e₁.turn (pt 0) := by
      have hl : ∀ q, q ∈ laneSide K₁ m .left → q ∈ laneSide K₁ m .right → q = e₁.turn (pt 0) := fun q h h' => L.strands.apart ⟨h, h'⟩
      cases s <;> cases s' <;> cases e₀ <;> first | exact absurd rfl hs | exact hl _ h1 h3 | exact hl _ h3 h1
    exact real_ne u (gA _ (N7_3Fin.realPt_mem u) (h4.trans L.left.goal.symm))

end
end IGBlueprint.Lib.N11_4Tgc
