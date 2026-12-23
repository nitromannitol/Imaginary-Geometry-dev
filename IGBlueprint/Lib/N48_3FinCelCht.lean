import IGBlueprint.Lib.N48_3FinCelExt
import IGBlueprint.Lib.N48_3FinCelGeo
import IGBlueprint.Lib.N48_2FinRev

/-!
# Node 48.3, the last clause: the chart of a detached component

`Tc f g`: the map `f⁻¹ ∘ g` of the half-plane with its limits at the boundary. Here `f` is the chart of the disk of the past and `g` is the chart of the
disk of the mark. `tc_ext`: it is a uniformization of the detached component. `tc_block`: it takes the traversal of the second disk to the block of
the reversed curve in the component.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N48_4Fin (Blk Cho Door)

local notation "I" => unitInterval

/-- The chart of the component. -/
def Tc (f g : SphereMap) : SphereMap := extendFrom half fun p => invFunOn f half (g p)

section
variable {c : Contour} {f g : SphereMap} {C D : Set ℂ} {B A₁ : Curve} {θ : I → ℝ}

/-- The chart and its values on the boundary. -/
theorem tc_basic (b : Blk c f C B θ) (hg : Extended g half (pt '' D)) (hD : D ⊆ C) :
    ContinuousOn (Tc f g) (closure half) ∧ MapsTo (Tc f g) half half ∧ MapsTo (Tc f g) (closure half) (closure half) ∧
      ∀ p ∈ closure half, f (Tc f g p) = g p := by
  obtain ⟨j, j1, j2⟩ := b.inv
  have hinj := b.unif.2.2.1.injOn
  have h1 : ∀ p ∈ half, ∃ w ∈ D, g p = pt w := fun p hp => by
    obtain ⟨w, hw, e⟩ := hg.1.2.2.1.mapsTo hp; exact ⟨w, hw, e.symm⟩
  have h2 : ∀ p ∈ half, invFunOn f half (g p) ∈ half ∧ f (invFunOn f half (g p)) = g p := fun p hp => by
    obtain ⟨w, hw, e⟩ := h1 p hp
    have h3 : ∃ y ∈ half, f y = g p := ⟨j w, (j2 w (hD hw)).1, (j2 w (hD hw)).2.trans e.symm⟩
    exact ⟨invFunOn_mem h3, invFunOn_eq h3⟩
  have h3 : ∀ p ∈ half, invFunOn f half (g p) = j (value (g p)) := fun p hp => by
    obtain ⟨w, hw, e⟩ := h1 p hp
    refine hinj (h2 p hp).1 ?_ ?_
    · rw [e]; exact (j2 w (hD hw)).1
    · rw [(h2 p hp).2, e]; exact (j2 w (hD hw)).2.symm
  have h4 : ContinuousOn (fun p => invFunOn f half (g p)) half := by
    refine ContinuousOn.congr ?_ h3
    refine j1.comp (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨w, hw, e⟩ := h1 p hp
      exact (WindSwap.continuousAt_value (by rw [e]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt (hg.1.2.2.2.1 p hp)
    · obtain ⟨w, hw, e⟩ := h1 p hp
      show value (g p) ∈ C
      rw [e]; exact hD hw
  obtain ⟨e1, e2, e3, e4⟩ := ext_fib h4 (fun p hp => subset_closure (h2 p hp).1) b.cf hg.2 (fun p hp => (h2 p hp).2) b.cnt
  exact ⟨e1, fun p hp => by show extendFrom half _ p ∈ half; rw [e2 hp]; exact (h2 p hp).1, e3, e4⟩

/-- The chart of the detached component is one to one onto. -/
theorem tc_bij (b : Blk c f C B θ) (hg : Extended g half (pt '' D)) (hD : D ⊆ C) {U : Set Sph} (hU : U ⊆ half)
    (hUD : ∀ p ∈ half, value (f p) ∈ D ↔ p ∈ U) : BijOn (Tc f g) half U := by
  obtain ⟨-, h2, -, h4⟩ := tc_basic b hg hD
  refine ⟨fun p hp => (hUD _ (h2 hp)).1 ?_, fun p hp p' hp' e => ?_, fun y hy => ?_⟩
  · rw [h4 p (subset_closure hp)]
    obtain ⟨w, hw, e⟩ := hg.1.2.2.1.mapsTo hp
    rw [← e]; exact hw
  · refine hg.1.2.2.1.injOn hp hp' ?_
    rw [← h4 p (subset_closure hp), ← h4 p' (subset_closure hp'), e]
  · have h5 := (hUD y (hU hy)).2 hy
    obtain ⟨p, hp, e⟩ := hg.1.2.2.1.surjOn ⟨_, h5, rfl⟩
    refine ⟨p, hp, b.unif.2.2.1.injOn (h2 hp) (hU hy) ?_⟩
    rw [h4 p (subset_closure hp), e]; exact (b.inC (hU hy)).1.symm

/-- **The chart in coordinates.** -/
theorem tc_crd {F : SphereMap} (hF : Extended F half (pt '' C)) (b : Blk c (F ∘ exchange) C B θ) (hg : Extended g half (pt '' D)) (hD : D ⊆ C) :
    DifferentiableOn ℂ (localCoord (Tc (F ∘ exchange) g)) H ∧ InjOn (localCoord (Tc (F ∘ exchange) g)) H ∧ ∀ w ∈ H,
      localCoord (Tc (F ∘ exchange) g) w ∈ H ∧ Tc (F ∘ exchange) g (pt w) = pt (localCoord (Tc (F ∘ exchange) g) w) ∧
        localCoord F (-(localCoord (Tc (F ∘ exchange) g) w)⁻¹) = localCoord g w := by
  obtain ⟨-, h2, -, h4⟩ := tc_basic b hg hD
  set T := Tc (F ∘ exchange) g with hT
  have hcF := N43_5Fin.conf_of_ext hF
  have hcg := N43_5Fin.conf_of_ext hg
  have k1 : ∀ w ∈ H, localCoord T w ∈ H ∧ T (pt w) = pt (localCoord T w) := fun w hw => by
    obtain ⟨τ, hτ, e⟩ := h2 ⟨w, hw, rfl⟩
    have e' : localCoord T w = τ := by show value (T (pt w)) = τ; rw [← e]; rfl
    rw [e']; exact ⟨hτ, e.symm⟩
  have k2 : ∀ w ∈ H, localCoord F (-(localCoord T w)⁻¹) = localCoord g w := fun w hw => by
    obtain ⟨h5, h6⟩ := k1 w hw
    have h7 := h4 (pt w) (subset_closure ⟨w, hw, rfl⟩)
    have h7 : F (exchange (T (pt w))) = g (pt w) := h7
    rw [h6, N6_3.exchange_pt (N43_5Fin.ne_zero_of_H h5)] at h7
    exact congrArg value h7
  have k3 : ∀ w ∈ H, localCoord T w = -(invFunOn (localCoord F) H (localCoord g w))⁻¹ := fun w hw => by
    rw [← k2 w hw, hcF.2.injOn.leftInvOn_invFunOn (N48_2Fin.inv_H (k1 w hw).1), inv_neg, inv_inv, neg_neg]
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hcF
  have hm : ∀ w ∈ H, invFunOn (localCoord F) H (localCoord g w) ∈ H := fun w hw => hinv.2.mapsTo (hD (hcg.2.mapsTo hw))
  refine ⟨?_, fun w hw w' hw' e => ?_, fun w hw => ⟨(k1 w hw).1, (k1 w hw).2, k2 w hw⟩⟩
  · refine DifferentiableOn.congr ?_ k3
    exact ((hinv.1.comp hcg.1 fun w hw => hD (hcg.2.mapsTo hw)).inv fun w hw => N43_5Fin.ne_zero_of_H (hm w hw)).neg
  · refine hcg.2.injOn hw hw' ?_
    rw [← k2 w hw, ← k2 w' hw', e]

/-- **The chart of the detached component.** -/
theorem tc_ext {F : SphereMap} (hF : Extended F half (pt '' C)) (b : Blk c (F ∘ exchange) C B θ) (hg : Extended g half (pt '' D)) (hD : D ⊆ C)
    {U : Set Sph} (hU : U ⊆ half) (hUr : IsRegion U) (hUD : ∀ p ∈ half, value ((F ∘ exchange) p) ∈ D ↔ p ∈ U) :
    Extended (Tc (F ∘ exchange) g) half U := by
  obtain ⟨h1, -, -, -⟩ := tc_basic b hg hD
  refine ⟨⟨N1_2.isRegion_half, hUr, tc_bij b hg hD hU hUD, h1.mono subset_closure, fun z hz _ => ?_⟩, h1⟩
  obtain ⟨w, hw, e⟩ := hz
  rw [← OnePoint.coe_injective e]
  exact ((tc_crd hF b hg hD).1 w hw).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)

/-- **The visits of the component.** -/
theorem tc_times (b : Blk c f C B θ) (hg : Extended g half (pt '' D)) (hD : D ⊆ C) {U : Set Sph} (hU : U ⊆ half)
    (hUD : ∀ p ∈ half, value (f p) ∈ D ↔ p ∈ U) {v : ℂ} {σ : I → I} (K : Lnk A₁ g (fw c v) (pt '' D) σ)
    (hlast : ∀ t, c.η t ∈ D → t ≤ c.through 0) (hfirst : ∀ t, c.η t ∈ D → c.through v ≤ t) :
    ∃ t : I → I, StrictMono t ∧ Continuous t ∧ (∀ s : I, Tc f g (A₁.run s) = B.run (t s)) ∧ (∀ s : I, A₁.run s ∈ half ↔ B.run (t s) ∈ U) ∧
      ∀ r : I, B.run r ∈ U → r ∈ range t := by
  obtain ⟨h1, h2, h3, h4⟩ := tc_basic b hg hD
  set φ : I → ℝ := fun u => c.through v + u / (1 - u) with hφ
  -- the times of the second disk are times of the first
  have hran : ∀ u : I, fw c v u ∈ pt '' D → (u : ℝ) < 1 ∧ φ u ∈ range θ := fun u hu => by
    have hu1 : (u : ℝ) < 1 := by
      refine lt_of_le_of_ne u.2.2 fun e => ?_
      rw [e, fw_one] at hu
      obtain ⟨w, -, e⟩ := hu
      exact OnePoint.coe_ne_infty _ e
    rw [fw_lt hu1] at hu
    have hu' : c.η (φ u) ∈ D := by
      obtain ⟨w, hw, e⟩ := hu
      rw [← OnePoint.coe_injective e]; exact hw
    exact ⟨hu1, b.ran _ (hlast _ hu') (hD hu')⟩
  have hcl : ∀ u ∈ closure {u : I | fw c v u ∈ pt '' D}, (u : ℝ) < 1 ∧ φ u ∈ range θ := by
    have hsub : {u : I | fw c v u ∈ pt '' D} ⊆ {u : I | ∃ s : I, usr (θ s - c.through v) = u ∧ c.through v ≤ θ s} := fun u hu => by
      obtain ⟨hu1, s, hs⟩ := hran u hu
      have h5 : θ s - c.through v = u / (1 - u) := by rw [hs]; simp only [hφ]; ring
      refine ⟨s, by rw [h5]; exact inv_usr hu1, ?_⟩
      have := inv_nonneg u.2.1 hu1
      linarith
    have hclosed : IsClosed {u : I | ∃ s : I, usr (θ s - c.through v) = u ∧ c.through v ≤ θ s} := by
      have hK : IsCompact {s : I | c.through v ≤ θ s} := (isClosed_le continuous_const b.cont).isCompact
      have hco : ContinuousOn (fun s : I => usr (θ s - c.through v)) {s : I | c.through v ≤ θ s} := by
        refine ((b.cont.sub continuous_const).continuousOn).div (continuous_const.add (b.cont.sub continuous_const)).continuousOn fun s hs => ?_
        have hs : c.through v ≤ θ s := hs
        have : 0 < 1 + (θ s - c.through v) := by linarith
        exact this.ne'
      have h6 := (hK.image_of_continuousOn hco).isClosed.preimage (continuous_subtype_val : Continuous (Subtype.val : I → ℝ))
      convert h6 using 1
      ext u
      exact ⟨fun ⟨s, h7, h8⟩ => ⟨s, h8, h7⟩, fun ⟨s, h8, h7⟩ => ⟨s, h7, h8⟩⟩
    intro u hu
    obtain ⟨s, h7, h8⟩ := closure_minimal hsub hclosed hu
    have h9 := usr_mem (sub_nonneg.2 h8)
    rw [h7] at h9
    refine ⟨h9.2, s, ?_⟩
    simp only [hφ]
    rw [← h7, usr_inv (sub_nonneg.2 h8)]; ring
  choose t ht using fun s : I => (hcl _ (K.ends s)).2
  have hlt : ∀ s, (σ s : ℝ) < 1 := fun s => (hcl _ (K.ends s)).1
  have tm : StrictMono t := fun s s' hs => by
    rw [← b.mono.lt_iff_lt, ht, ht]
    exact add_lt_add_right (inv_lt (K.mono hs) (hlt s')) _
  have tc : Continuous t := by
    refine (b.cont.isClosedEmbedding b.mono.injective).isInducing.continuous_iff.2 ?_
    have e : θ ∘ t = fun s => c.through v + (σ s : ℝ) / (1 - σ s) := funext ht
    rw [e]
    have h5 : Continuous fun s => (σ s : ℝ) := continuous_subtype_val.comp K.cont
    exact continuous_const.add (h5.div (continuous_const.sub h5) fun s => by have := hlt s; exact (by linarith : (0:ℝ) < 1 - σ s).ne')
  have hfB : ∀ s : I, f (B.run (t s)) = g (A₁.run s) := fun s => by
    rw [b.eq, ht, K.eq, fw_lt (hlt s)]
  have hmem : ∀ s : I, A₁.run s ∈ half → B.run (t s) ∈ half := fun s hs => by
    refine b.bd _ (b.trace ▸ ⟨_, (t s).2, rfl⟩) ?_
    rw [hfB]
    obtain ⟨w, hw, e⟩ := hg.1.2.2.1.mapsTo hs
    exact ⟨w, hD hw, e⟩
  have hA₁ : ∀ s : I, A₁.run s ∈ closure half := fun s => K.trace ▸ ⟨_, s.2, rfl⟩
  have heq : ∀ s : I, A₁.run s ∈ half → Tc f g (A₁.run s) = B.run (t s) := fun s hs => by
    refine b.unif.2.2.1.injOn (h2 hs) (hmem s hs) ?_
    rw [h4 _ (subset_closure hs), hfB]
  refine ⟨t, tm, tc, ?_, fun s => ?_, fun r hr => ?_⟩
  · have hd : Dense {s : I | A₁.run s ∈ half} := by
      refine dense_iff_inter_open.2 fun O hO ⟨s, hs⟩ => ?_
      have : Nontrivial I := ⟨0, 1, zero_ne_one⟩
      obtain ⟨a', b', hab, hO'⟩ := hO.exists_Ioo_subset ⟨s, hs⟩
      obtain ⟨r, r1, r2, r3⟩ := K.dns hab
      exact ⟨r, hO' ⟨r1, r2⟩, r3⟩
    have c1 : Continuous fun s : I => Tc f g (A₁.run s) :=
      h1.comp_continuous ((N36_2Fin.cont A₁).comp continuous_subtype_val) hA₁
    have c2 : Continuous fun s : I => B.run (t s) := (N36_2Fin.cont B).comp (continuous_subtype_val.comp tc)
    exact fun s => congrFun (Continuous.ext_on hd c1 c2 fun s hs => heq s hs) s
  · constructor
    · intro hs
      refine (hUD _ (hmem s hs)).1 ?_
      rw [hfB]
      obtain ⟨w, hw, e⟩ := hg.1.2.2.1.mapsTo hs
      rw [← e]; exact hw
    · intro hs
      refine K.bd _ (hA₁ s) ?_
      have h5 := (hUD _ (hU hs)).2 hs
      rw [← hfB, (b.inC (hU hs)).1]
      exact ⟨_, h5, rfl⟩
  · have h5 := (hUD _ (hU hr)).2 hr
    rw [b.eq] at h5
    have h5 : c.η (θ r) ∈ D := h5
    have h6 := hfirst _ h5
    obtain ⟨s, hs⟩ := K.ran ⟨_, (usr_mem (sub_nonneg.2 h6)).1⟩ (by
      show fw c v (usr (θ r - c.through v)) ∈ _
      rw [fw_usr h6]; exact ⟨_, h5, rfl⟩)
    refine ⟨s, b.mono.injective ?_⟩
    rw [ht]
    simp only [hφ]
    rw [hs]
    show c.through v + usr (θ r - c.through v) / (1 - usr (θ r - c.through v)) = θ r
    rw [usr_inv (sub_nonneg.2 h6)]; ring

/-- **The block of the curve in the component.** -/
theorem tc_block (hT : ContinuousOn (Tc f g) (closure half)) (hA : A₁.trace ⊆ closure half) {U : Set Sph} {t : I → I} (tm : StrictMono t)
    (tc : Continuous t) (h1 : ∀ s : I, Tc f g (A₁.run s) = B.run (t s)) (h2 : ∀ s : I, A₁.run s ∈ half ↔ B.run (t s) ∈ U)
    (h3 : ∀ r : I, B.run r ∈ U → r ∈ range t) (hd : ∀ s s' : I, s < s' → ∃ r, s < r ∧ r < s' ∧ A₁.run r ∈ half) :
    B.inBlock U = A₁.map (Tc f g) ∧ B.firstIn U = t 0 ∧ B.lastIn U = t 1 := by
  have hsub : ∀ r ∈ B.inRegion U, ∃ s : I, (t s : ℝ) = r := fun r hr => by
    obtain ⟨s, hs⟩ := h3 ⟨r, hr.1⟩ hr.2
    exact ⟨s, congrArg Subtype.val hs⟩
  have hb : BddBelow (B.inRegion U) := ⟨0, fun r hr => hr.1.1⟩
  have hb' : BddAbove (B.inRegion U) := ⟨1, fun r hr => hr.1.2⟩
  have hin : ∀ s : I, A₁.run s ∈ half → (t s : ℝ) ∈ B.inRegion U := fun s hs => ⟨(t s).2, (h2 s).1 hs⟩
  have hne : (B.inRegion U).Nonempty := by
    obtain ⟨r, -, -, h⟩ := hd 0 1 zero_lt_one; exact ⟨_, hin r h⟩
  have c0 : Continuous fun s : I => (t s : ℝ) := continuous_subtype_val.comp tc
  have e0 : B.firstIn U = t 0 := by
    refine le_antisymm ?_ (le_csInf hne fun r hr => ?_)
    · refine le_of_forall_gt fun y hy => ?_
      obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage c0) (0 : I) hy
      obtain ⟨r, r1, r2, r3⟩ := hd 0 ⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩ (show (0:ℝ) < min (ε / 2) 1 by positivity)
      refine (csInf_le hb (hin r r3)).trans_lt (h5 ?_)
      have r1 : (0:ℝ) < r := r1
      have r2 : (r:ℝ) < min (ε / 2) 1 := r2
      show |(r:ℝ) - 0| < ε
      rw [sub_zero, abs_of_pos r1]
      linarith [min_le_left (ε / 2) 1]
    · obtain ⟨s, rfl⟩ := hsub r hr
      exact tm.monotone s.2.1
  have e1 : B.lastIn U = t 1 := by
    refine le_antisymm (csSup_le hne fun r hr => ?_) ?_
    · obtain ⟨s, rfl⟩ := hsub r hr
      exact tm.monotone s.2.2
    · refine le_of_forall_lt fun y hy => ?_
      obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 (isOpen_Ioi.preimage c0) (1 : I) hy
      obtain ⟨r, r1, r2, r3⟩ := hd ⟨max (1 - ε / 2) 0, le_max_right _ _, max_le (by linarith) zero_le_one⟩ 1
        (show max (1 - ε / 2) 0 < (1:ℝ) from max_lt (by linarith) zero_lt_one)
      refine lt_of_lt_of_le (h5 ?_) (le_csSup hb' (hin r r3))
      have r1 : max (1 - ε / 2) 0 < (r:ℝ) := r1
      have r2 : (r:ℝ) < 1 := r2
      show |(r:ℝ) - 1| < ε
      rw [abs_of_neg (by linarith)]
      linarith [le_max_left (1 - ε / 2) 0]
  refine ⟨?_, e0, e1⟩
  have hlt : (t 0 : ℝ) < t 1 := tm zero_lt_one
  have hpos : (0:ℝ) < t 1 - t 0 := sub_pos.2 hlt
  -- the change of the clock
  let φ : I → I := fun s => ⟨((t s : ℝ) - t 0) / (t 1 - t 0), div_nonneg (sub_nonneg.2 (tm.monotone s.2.1)) hpos.le,
    (div_le_one hpos).2 (sub_le_sub_right (show (t s : ℝ) ≤ t 1 from tm.monotone s.2.2) _)⟩
  have pm : StrictMono φ := fun s s' hs => by
    show ((t s : ℝ) - t 0) / (t 1 - t 0) < ((t s' : ℝ) - t 0) / (t 1 - t 0)
    exact div_lt_div_of_pos_right (sub_lt_sub_right (show (t s : ℝ) < t s' from tm hs) _) hpos
  have pc : Continuous φ := ((c0.sub continuous_const).div_const _).subtype_mk _
  have ps : Surjective φ := fun y => by
    have p0 : φ 0 = 0 := Subtype.ext (by show ((t 0 : ℝ) - t 0) / _ = 0; rw [sub_self, zero_div])
    have p1 : φ 1 = 1 := Subtype.ext (by show ((t 1 : ℝ) - t 0) / _ = 1; exact div_self hpos.ne')
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le_one' I) pc.continuousOn (show y ∈ Icc (φ 0) (φ 1) by rw [p0, p1]; exact ⟨y.2.1, y.2.2⟩)
    exact ⟨x, hx⟩
  unfold Curve.inBlock Curve.part Curve.map
  rw [e0, e1]
  have hr1 : ContinuousOn (fun s : ℝ => B.run (t 0 + (t 1 - t 0) * s)) I := ((N36_2Fin.cont B).comp (by fun_prop)).continuousOn
  have hr2 : ContinuousOn (Tc f g ∘ A₁.run) I := hT.comp (N36_2Fin.cont A₁).continuousOn fun s hs => hA ⟨s, hs, rfl⟩
  obtain ⟨p, p1, p2⟩ := exists_raw hr1
  obtain ⟨p', q1, q2⟩ := exists_raw hr2
  rw [p2, q2]
  suffices hm : matchCost p' p = 0 from (Quot.sound hm : Curve.ofRaw p' = Curve.ofRaw p).symm
  refine N1_2.matchCost_eq_zero_of (pm.orderIsoOfSurjective φ ps) fun s => ?_
  rw [q1, p1]
  show Tc f g (A₁.run s) = B.run (t 0 + (t 1 - t 0) * (((t s : ℝ) - t 0) / (t 1 - t 0)))
  rw [mul_div_cancel₀ _ hpos.ne', add_sub_cancel, h1]

end

end IGBlueprint.Lib.N48_3Fin
