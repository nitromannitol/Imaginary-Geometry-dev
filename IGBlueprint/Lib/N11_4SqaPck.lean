import IGBlueprint.Lib.N11_4SqaPln
import IGBlueprint.Lib.N11_4SqaWrd

/-! # Node 11.4, shutting a gate: the chord with the gate shut

`front_eq`: what lies before the gate, in the half plane. `Pk`: the chart `ψ` of the domain with the gate shut, and the moved word. `Pk.read`: the readings agree.
`Pk.free`: no mark on the gate but at the middle of its end. `Pk.ends`: the weights on the two halves of the end are those of the rails. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not half_cases Inv_spec)
open IGBlueprint.Lib.N14_1FinTrcLst (real_inj real_pole real_zero)
open IGBlueprint.Lib.N11_4Sqb (strip strip_sub front_pt)
open IGBlueprint.Lib.N9_3Fin (Cht)

variable {far : Bool} {δ : ℝ} {d : ChordData} {g : ℂ → Sph} {G : Gate} {ψ : SphereMap} {S : Set ℝ} {h : ℝ → ℝ} {w' : Word}

theorem front_eq (hd : d.good) (L : Lg G) (ge : EqOn (d.f ∘ G) g long) :
    half ∩ d.f ⁻¹' frontOf d.region g = Fr G ∧ d.f '' Fr G = frontOf d.region g := by
  have e : ∀ z ∈ long, d.f (G z) = g z := ge
  have tl : ∀ t ∈ transverse, t ∈ long := fun t ht => withRails_sub_long ht.1
  have ml := strip_sub front_pt
  have m1 := L.start
  have fr : frontOf d.region g ⊆ d.region \ g '' transverse := connectedComponentIn_subset _ _
  have s1 : d.f '' Fr G ⊆ frontOf d.region g := by
    refine (isPreconnected_connectedComponentIn.image d.f (hd.2.1.2.mono fun q hq => subset_closure (connectedComponentIn_subset _ _ hq).1)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn m1, e _ ml⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    have h1 := connectedComponentIn_subset _ _ hq
    refine ⟨⟨q, h1.1, rfl⟩, ?_⟩
    rintro ⟨t, ht, k⟩
    rw [← e t (tl t ht)] at k
    have clt : G t ∈ closure half := by
      by_cases ht' : t ∈ rect
      · exact subset_closure (L.up t (rect_strip ht'))
      · obtain ⟨v, -, e'⟩ := L.line t (tl t ht) (not_rect ⟨ht.1, ht'⟩)
        rw [e']; exact real_closed v
    have h2 : G t ∈ half := half_of_region hd clt (by rw [k]; exact ⟨q, h1.1, rfl⟩)
    refine h1.2 ⟨t, ?_, hd.2.1.1.2.2.1.injOn h2 h1.1 k⟩
    rw [arc_zero]; exact ht
  have fm : g ⟨-1, 1/2⟩ ∈ frontOf d.region g := by
    rw [← e _ ml]; exact s1 ⟨_, mem_connectedComponentIn m1, rfl⟩
  have s2 : half ∩ d.f ⁻¹' frontOf d.region g ⊆ Fr G := by
    refine (N11_4Tfr.ret_conn hd.2.1 hd.2.2 isPreconnected_connectedComponentIn (fr.trans sdiff_subset)).subset_connectedComponentIn
      ⟨m1.1, by rw [mem_preimage, e _ ml]; exact fm⟩ ?_
    rintro q ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨t, ht, rfl⟩
    rw [arc_zero] at ht
    exact (fr h2).2 ⟨t, ht, (e t (tl t ht)).symm⟩
  refine ⟨s2.antisymm fun q hq => ⟨(connectedComponentIn_subset _ _ hq).1, s1 ⟨q, hq, rfl⟩⟩, s1.antisymm fun q hq => ?_⟩
  obtain ⟨u, hu, rfl⟩ := (fr hq).1
  exact ⟨u, s2 ⟨hu, hq⟩, rfl⟩

/-- The chart of the domain with the gate shut, and the moved word. -/
structure Pk (far : Bool) (δ : ℝ) (d : ChordData) (g : ℂ → Sph) (G : Gate) (ψ : SphereMap) (S : Set ℝ) (h : ℝ → ℝ) (w' : Word) : Prop where
  good : d.good
  cuts : Cuts far δ d g
  L : Lg G
  ge : EqOn (d.f ∘ G) g long
  near : pt 0 ∈ closure (Fr G)
  H : Sd far (G '' arc 4) (G ⟨4, 1/2⟩) ψ S h
  ready : w'.ready
  mrk : ∀ v ∈ w'.marks, v ≠ 0 → ∃ u ∈ d.w.marks, u ≠ 0 ∧ u ∈ S ∧ h u = v
  rd : ∀ s : Side, ∀ y ∈ S, y ∈ s.ray → (∀ u ∈ S, h u = h y → u = y) → h y ∈ s.ray ∧ w'.cum s |h y| = d.w.cum s |y|

/-- The gate in the new chart. -/
def bk (ψ : SphereMap) (G : Gate) : Gate := fun z => InverseOn ψ (closure half) (G z)

/-- The new chord. -/
def shc (d : ChordData) (ψ : SphereMap) (w' : Word) : ChordData := ⟨w', d.f ∘ ψ⟩

namespace Pk

theorem wide (P : Pk far δ d g G ψ S h w') : ψ '' half = Fr G ∪ G '' rect := P.L.wide P.near P.H

theorem mem (P : Pk far δ d g G ψ S h w') {z : ℂ} (hz : z ∈ long) : G z ∈ ψ '' closure half := by
  rw [← closure_img P.H.cht]
  have h1 : G z ∈ closure (G '' rect) := ((P.L.cont z hz).mono rect_sub_long).mem_closure_image (long_closure hz)
  exact closure_mono (by rw [P.wide]; exact subset_union_right) h1

theorem bk_cl (P : Pk far δ d g G ψ S h w') {z : ℂ} (hz : z ∈ long) : bk ψ G z ∈ closure half := ((Inv_spec P.H.cht).2 _ (P.mem hz)).1
theorem bk_eq (P : Pk far δ d g G ψ S h w') {z : ℂ} (hz : z ∈ long) : ψ (bk ψ G z) = G z := ((Inv_spec P.H.cht).2 _ (P.mem hz)).2

theorem bk_cont (P : Pk far δ d g G ψ S h w') : ContinuousOn (bk ψ G) long := (Inv_spec P.H.cht).1.comp P.L.cont fun _ hz => P.mem hz

theorem bk_inj (P : Pk far δ d g G ψ S h w') : InjOn (bk ψ G) long := fun x hx y hy e => P.L.inj hx hy (by rw [← P.bk_eq hx, ← P.bk_eq hy, e])

theorem bk_up (P : Pk far δ d g G ψ S h w') : MapsTo (bk ψ G) rect half := fun z hz => by
  have h1 : G z ∈ ψ '' half := by rw [P.wide]; exact .inr ⟨z, hz, rfl⟩
  obtain ⟨p, hp, e⟩ := h1
  have hl := rect_sub_long hz
  rw [P.H.cht.inj (P.bk_cl hl) (subset_closure hp) ((P.bk_eq hl).trans e.symm)]
  exact hp

/-- The end line and the rails are on the line of the new chart. -/
theorem bk_real (P : Pk far δ d g G ψ S h w') {z : ℂ} (hz : z ∈ long) (hi : z.im = 0 ∨ z.im = 1 ∨ z.re = 4) (hn : z ≠ ⟨4, 1/2⟩) :
    ∃ x : ℝ, bk ψ G z = realPt x := by
  rcases half_cases (P.bk_cl hz) with k | k | ⟨x, k⟩
  · exfalso
    rcases hi with h1 | h1 | h1
    · obtain ⟨v, -, e⟩ := P.L.line z hz (.inl h1)
      have := P.H.cht.up k
      rw [P.bk_eq hz, e] at this; exact real_not v this
    · obtain ⟨v, -, e⟩ := P.L.line z hz (.inr h1)
      have := P.H.cht.up k
      rw [P.bk_eq hz, e] at this; exact real_not v this
    · exact disjoint_left.1 P.H.off ⟨_, k, P.bk_eq hz⟩ ⟨z, ⟨h1, hz.2⟩, rfl⟩
  · exfalso
    have e := P.bk_eq hz
    rw [k] at e
    cases far
    · rw [P.H.topF rfl] at e; exact P.L.pole_not ⟨z, hz, e.symm⟩
    · rw [P.H.topT rfl] at e
      exact hn (P.L.inj hz ⟨four_four, by norm_num⟩ e.symm)
  · exact ⟨x, k⟩

/-- No mark sits on the gate but at the middle of its end. -/
theorem free (P : Pk far δ d g G ψ S h w') {z : ℂ} (hz : z ∈ long) (hn : z ≠ ⟨4, 1/2⟩) {r : ℝ} (e : bk ψ G z = realPt r) : r ≠ 0 ∧ r ∉ w'.marks := by
  have e1 := P.bk_eq hz
  rw [e] at e1
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [real_zero, P.H.zero] at e1
    exact P.L.zero_not ⟨z, hz, e1.symm⟩
  refine ⟨r0, fun hr => ?_⟩
  obtain ⟨u, hu, -, huS, rfl⟩ := P.mrk r hr r0
  rcases P.H.img u huS with k | ⟨-, k⟩
  · rw [k] at e1
    refine P.cuts.marks u hu ⟨z, hz, ?_⟩
    have := P.ge hz
    rw [← this, e1]; rfl
  · rw [k] at e1
    exact hn (P.L.inj ⟨four_four, by norm_num⟩ hz e1).symm

/-- **The readings agree** where both charts are on the line. -/
theorem read (P : Pk far δ d g G ψ S h w') {p : Sph} (hp : p ∈ closure half) (h1 : p ∉ half) (h2 : ψ p ∉ half) :
    d.sameReading (shc d ψ w') (ψ p) p := by
  have ch : G ⟨4, 1/2⟩ ∈ half := P.L.up _ ⟨four_four, by norm_num⟩
  rcases half_cases hp with k | rfl | ⟨x, rfl⟩
  · exact absurd k h1
  · cases far
    · exact .inl ⟨P.H.topF rfl, rfl⟩
    · rw [P.H.topT rfl] at h2; exact absurd ch h2
  · rcases half_cases (P.H.cht.maps hp) with k | k | ⟨y, k⟩
    · exact absurd k h2
    · exact absurd k (P.H.nop x)
    · by_cases y0 : y = 0
      · right; left
        rw [y0, real_zero] at k
        exact ⟨k, P.H.cht.inj hp zero_mem_closure_half (k.trans P.H.zero.symm)⟩
      · right; right
        obtain ⟨hyS, e⟩ := P.H.inv x y k
        obtain ⟨s, hs⟩ : ∃ s : Side, y ∈ s.ray := by
          rcases lt_or_gt_of_ne y0 with h3 | h3
          · exact ⟨.left, show (0 : ℝ) < -1 * y by linarith⟩
          · exact ⟨.right, show (0 : ℝ) < 1 * y by linarith⟩
        obtain ⟨h3, h4⟩ := P.rd s y hyS hs fun u hu e' => by
          rw [e] at e'
          rcases P.H.img u hu with h5 | ⟨-, h5⟩
          · rw [e', k] at h5; exact (real_inj h5).symm
          · rw [e', k] at h5; exact absurd ch (by rw [← h5]; exact real_not y)
        rw [e] at h3 h4
        exact ⟨s, y, hs, x, h3, k, rfl, h4.symm⟩

/-- **The weights on the two halves of the end are those of the rails.** -/
theorem ends (P : Pk far δ d g G ψ S h w') {s : Side} {v : ℝ} (hv : v ∈ s.ray) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hn : y ≠ 1/2)
    (e : d.f (ψ (realPt v)) = g ⟨4, y⟩) {x : ℝ} (hx : bk ψ G ⟨0, if y < 1/2 then 0 else 1⟩ = realPt x) : w'.cum s |v| = w'.cum s |x| := by
  obtain ⟨c, hc, hcy, hx⟩ : ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ (1/2 : ℝ) ∉ uIcc c y ∧ bk ψ G ⟨0, c⟩ = realPt x := by
    by_cases k : y < 1/2
    · rw [ite_eq_left k] at hx
      refine ⟨0, .inl rfl, ?_, hx⟩
      rw [uIcc_of_le hy.1.le]; exact fun h => by linarith [h.2]
    · rw [ite_eq_right k] at hx
      refine ⟨1, .inr rfl, ?_, hx⟩
      rw [uIcc_of_ge hy.2.le]
      exact fun h => hn (le_antisymm h.1 (not_lt.1 k))
  have cI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
  have hyl : (⟨4, y⟩ : ℂ) ∈ long := ⟨four_four, hy.1.le, hy.2.le⟩
  -- the point of the end
  have ev : bk ψ G ⟨4, y⟩ = realPt v := by
    have e1 : d.f (G ⟨4, y⟩) = g ⟨4, y⟩ := P.ge hyl
    have r1 := P.cuts.inside _ hyl hy
    have h1 : ψ (realPt v) ∈ half := half_of_region P.good (P.H.cht.maps (real_closed v)) (by rw [e]; exact r1)
    have h2 : G ⟨4, y⟩ ∈ half := P.L.up _ ⟨four_four, hy⟩
    have h3 := P.good.2.1.1.2.2.1.injOn h1 h2 (e.trans e1.symm)
    exact P.H.cht.inj (P.bk_cl hyl) (real_closed v) ((P.bk_eq hyl).trans h3.symm)
  set A : Set ℂ := (fun t : ℝ => (⟨t, c⟩ : ℂ)) '' Icc 0 4 ∪ (fun t : ℝ => (⟨4, t⟩ : ℂ)) '' uIcc c y with hA
  have cA : IsPreconnected A := by
    refine IsPreconnected.union ⟨4, c⟩ ⟨4, by norm_num, rfl⟩ ⟨c, left_mem_uIcc, rfl⟩ ?_ ?_
    · exact isPreconnected_Icc.image _ (hor_cont c).continuousOn
    · exact isPreconnected_uIcc.image _ (ver_cont 4).continuousOn
  have hA1 : ∀ z ∈ A, z ∈ long ∧ z ≠ ⟨4, 1/2⟩ ∧ (z.im = 0 ∨ z.im = 1 ∨ z.re = 4) := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨⟨abs_le.2 ⟨by linarith [ht.1], ht.2⟩, cI⟩, fun k => ?_, ?_⟩
      · have k1 : c = 1/2 := congrArg Complex.im k
        exact hcy (k1 ▸ left_mem_uIcc)
      · rcases hc with k | k <;> [exact .inl k; exact .inr (.inl k)]
    · refine ⟨⟨four_four, (convex_Icc (0 : ℝ) 1).ordConnected.uIcc_subset cI ⟨hy.1.le, hy.2.le⟩ ht⟩, fun k => ?_, .inr (.inr rfl)⟩
      have k1 : t = 1/2 := congrArg Complex.im k
      exact hcy (k1 ▸ ht)
  set u : ℂ → ℝ := fun z => (value (bk ψ G z)).re with hu
  have ue : ∀ z (r : ℝ), bk ψ G z = realPt r → u z = r := fun z r k => by simp only [hu, k]; rfl
  have uc : ContinuousOn u A := Complex.continuous_re.comp_continuousOn
    ((N10_8Fin.Wc.value_cont (K := {p | p ≠ pole}) (fun h => h rfl)).comp (P.bk_cont.mono fun z hz => (hA1 z hz).1) fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hA1 z hz
      obtain ⟨r, k⟩ := P.bk_real h1 h3 h2
      show bk ψ G z ≠ pole
      rw [k]; exact real_pole r)
  have cu := (cA.image u uc).ordConnected
  have m1 : v ∈ u '' A := ⟨⟨4, y⟩, .inr ⟨y, right_mem_uIcc, rfl⟩, ue _ _ ev⟩
  have m2 : x ∈ u '' A := ⟨⟨0, c⟩, .inl ⟨0, by norm_num, rfl⟩, ue _ _ hx⟩
  refine (cum_const P.ready.1 hv fun r hr => ?_).2
  obtain ⟨z, hz, rfl⟩ := cu.uIcc_subset m1 m2 hr
  obtain ⟨h1, h2, h3⟩ := hA1 z hz
  obtain ⟨r, k⟩ := P.bk_real h1 h3 h2
  rw [ue z r k]
  exact (P.free h1 h2 k).2

end Pk

end IGBlueprint.Lib.N11_4Sqa
