import IGBlueprint.Lib.N29_1Y
import IGBlueprint.Lib.N27_3FinSide

/-!
# Two proper lines and an open map which carries one to the other: the sides are carried

`sides_carried`: `Φ` is continuous and open on the open connected set `S`, a point of `S` is on the line `f` exactly when its image is on the line `k`. If one
point of `S` above `f` has its image above `k`, then on `S` "above `f`" and "image above `k`" are the same. Off `f` the truth of "same side" is locally constant, and in
a straight chart at a point of `f` it is the same above and below, since `Φ` is open there and `k` has both its sides at every point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Dme

open IGBlueprint.Lib.N29_1

variable {f k : ℝ → ℂ}

/-- A global straight chart at a point of a proper line. -/
theorem chart_at (hf : ProperLine f) (s : ℝ) : ∃ F : ℂ ≃ₜ ℂ, StraightChart f s F ∧ F (f s) = 0 := by
  set w : ℝ → ℂ := fun u => f (s - 1 + 2 * u) with hw
  obtain ⟨G, L, -, hm, hi⟩ := N27_3Fin.exists_flat_arc (w := w) ((hf.cont.comp (by fun_prop)).continuousOn)
    (fun a _ b _ h => by have := hf.inj h; linarith)
  set F : ℂ ≃ₜ ℂ := G.trans (Homeomorph.addRight (-G (f s))) with hF
  have Fe : ∀ z, F z = G z - G (f s) := fun z => (sub_eq_add_neg _ _).symm
  have F0 : F (f s) = 0 := by rw [Fe, sub_self]
  have back : ∀ t, f t = w ((t - s + 1) / 2) := fun t => by
    show f t = f _; congr 1; ring
  have mem : ∀ t ∈ Ioo (s - 1) (s + 1), (t - s + 1) / 2 ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have sI : s ∈ Ioo (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
  have im0 : ∀ t ∈ Ioo (s - 1) (s + 1), (G (f t)).im = 0 := fun t ht => by rw [back]; exact hi _ (mem t ht)
  refine ⟨F, ⟨univ, isOpen_univ, mem_univ _, F.continuous.continuousOn, F.injective.injOn, fun W _ hW => F.isOpenMap W hW, F0,
    Ioo (s - 1) (s + 1), Ioo_mem_nhds sI.1 sI.2, fun a ha b hb hab => ?_, fun t ht => ?_⟩, F0⟩
  · show (F (f a)).re < (F (f b)).re
    rw [Fe, Fe, Complex.sub_re, Complex.sub_re]
    refine sub_lt_sub_right ?_ _
    rw [back a, back b]
    exact hm (mem a ha) (mem b hb) (by linarith)
  · show (F (f t)).im = 0
    rw [Fe, Complex.sub_im, im0 t ht, im0 s sI, sub_zero]

theorem not_both (hf : ProperLine f) {z : ℂ} (h : z ∈ upSet f) (h' : z ∈ downSet f) : False := by
  obtain ⟨-, -, d, -⟩ := hf.sides
  exact Set.disjoint_left.1 d h h'

theorem off_iff (hf : ProperLine f) {z : ℂ} : z ∉ range f ↔ z ∈ upSet f ∨ z ∈ downSet f := by
  obtain ⟨-, -, -, c, -⟩ := hf.sides
  exact (Set.ext_iff.1 c z).symm

/-- "Same side" for the point `z`. -/
def Same (f k : ℝ → ℂ) (Φ : ℂ → ℂ) (z : ℂ) : Prop := z ∈ upSet f ↔ Φ z ∈ upSet k

variable {S : Set ℂ} {Φ : ℂ → ℂ}

theorem near_off (hf : ProperLine f) (hk : ProperLine k) (So : IsOpen S) (Φc : ContinuousOn Φ S) {w : ℂ} (hw : w ∈ S)
    (h : w ∉ range f) (h' : Φ w ∉ range k) : (∀ᶠ z in 𝓝 w, Same f k Φ z) ∨ ∀ᶠ z in 𝓝 w, ¬ Same f k Φ z := by
  have c := Φc.continuousAt (So.mem_nhds hw)
  obtain ⟨fu, fd, -⟩ := hf.sides
  obtain ⟨ku, kd, -⟩ := hk.sides
  rcases (off_iff hf).1 h with a | a <;> rcases (off_iff hk).1 h' with b | b
  · left; filter_upwards [fu.mem_nhds a, c (ku.mem_nhds b)] with z h1 h2 using ⟨fun _ => h2, fun _ => h1⟩
  · right; filter_upwards [fu.mem_nhds a, c (kd.mem_nhds b)] with z h1 h2 using fun e => not_both hk (e.1 h1) h2
  · right; filter_upwards [fd.mem_nhds a, c (ku.mem_nhds b)] with z h1 h2 using fun e => not_both hf (e.2 h2) h1
  · left; filter_upwards [fd.mem_nhds a, c (kd.mem_nhds b)] with z h1 h2 using
      ⟨fun e => (not_both hf e h1).elim, fun e => (not_both hk e h2).elim⟩

theorem near_on (hf : ProperLine f) (hk : ProperLine k) (So : IsOpen S) (Φc : ContinuousOn Φ S)
    (Φo : ∀ U ⊆ S, IsOpen U → IsOpen (Φ '' U)) (av : ∀ w ∈ S, w ∈ range f ↔ Φ w ∈ range k) {s : ℝ} (hs : f s ∈ S) :
    (∀ᶠ z in 𝓝 (f s), z ∉ range f → Same f k Φ z) ∨ ∀ᶠ z in 𝓝 (f s), z ∉ range f → ¬ Same f k Φ z := by
  obtain ⟨F, ch, F0⟩ := chart_at hf s
  obtain ⟨W, hW, Sp, Sm, pr, hz⟩ := two_sided hf ch
  have F0' : F.symm 0 = f s := by rw [← F0, F.symm_apply_apply]
  have pre : F.symm ⁻¹' (W ∩ S) ∈ 𝓝 (0 : ℂ) :=
    F.symm.continuous.continuousAt.preimage_mem_nhds (by rw [F0']; exact inter_mem hW (So.mem_nhds hs))
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 pre
  set N : Set ℂ := F ⁻¹' ball 0 r with hN
  have No : IsOpen N := isOpen_ball.preimage F.continuous
  have cN : f s ∈ N := by show F (f s) ∈ ball 0 r; rw [F0]; exact mem_ball_self r0
  have NW : ∀ z ∈ N, z ∈ W ∧ z ∈ S := fun z h => by
    have : F.symm (F z) ∈ W ∩ S := hr h
    rwa [F.symm_apply_apply] at this
  -- the two halves
  set Vp : Set ℂ := F.symm '' (ball 0 r ∩ {z | 0 < z.im}) with hVp
  set Vm : Set ℂ := F.symm '' (ball 0 r ∩ {z | z.im < 0}) with hVm
  have cp : IsPreconnected Vp :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ F.symm.continuous.continuousOn
  have cm : IsPreconnected Vm :=
    ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected.image _ F.symm.continuous.continuousOn
  have pp : ∀ z ∈ Vp, z ∈ S ∧ z ∈ Sp := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : F.symm q ∈ W ∩ S := hr hq.1
    exact ⟨h1.2, (hz _ h1.1).1 (by rw [F.apply_symm_apply]; exact hq.2)⟩
  have pm : ∀ z ∈ Vm, z ∈ S ∧ z ∈ Sm := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : F.symm q ∈ W ∩ S := hr hq.1
    exact ⟨h1.2, (hz _ h1.1).2.1 (by rw [F.apply_symm_apply]; exact hq.2)⟩
  have split : ∀ z ∈ N, z ∉ range f → z ∈ Vp ∨ z ∈ Vm := by
    intro z h hn
    rcases lt_trichotomy (F z).im 0 with a | a | a
    · exact Or.inr ⟨F z, ⟨h, a⟩, F.symm_apply_apply z⟩
    · exact (hn ((hz z (NW z h).1).2.2 a)).elim
    · exact Or.inl ⟨F z, ⟨h, a⟩, F.symm_apply_apply z⟩
  obtain ⟨-, -, -, cov⟩ := pr.props hf
  have offp : ∀ z ∈ Sp, z ∉ range f := fun z h => by have : z ∈ Sp ∪ Sm := Or.inl h; rwa [cov] at this
  have offm : ∀ z ∈ Sm, z ∉ range f := fun z h => by have : z ∈ Sp ∪ Sm := Or.inr h; rwa [cov] at this
  obtain ⟨ku, kd, kdis, kcov, -⟩ := hk.sides
  have one : ∀ V : Set ℂ, IsPreconnected V → (∀ z ∈ V, z ∈ S ∧ z ∉ range f) → Φ '' V ⊆ upSet k ∨ Φ '' V ⊆ downSet k := by
    intro V hV h
    refine (hV.image Φ (Φc.mono fun z hz => (h z hz).1)).subset_or_subset ku kd kdis ?_
    rw [kcov]
    rintro _ ⟨z, hz, rfl⟩ h1
    exact (h z hz).2 ((av z (h z hz).1).2 h1)
  -- the image of `N` meets both sides
  have on : Φ (f s) ∈ range k := (av _ hs).1 ⟨s, rfl⟩
  have nb : Φ '' N ∈ 𝓝 (Φ (f s)) := (Φo N (fun z h => (NW z h).2) No).mem_nhds ⟨_, cN, rfl⟩
  have cl := hk.subset_closure_sides on
  have meet : ∀ T : Set ℂ, Φ (f s) ∈ closure T → (∀ z ∈ T, z ∉ range k) → ∃ z, (z ∈ Vp ∨ z ∈ Vm) ∧ Φ z ∈ T := by
    intro T hT hoff
    obtain ⟨_, ⟨z, hzN, rfl⟩, hzT⟩ := mem_closure_iff_nhds.1 hT _ nb
    exact ⟨z, split z hzN fun h => hoff _ hzT ((av z (NW z hzN).2).1 h), hzT⟩
  obtain ⟨z1, h1, e1⟩ := meet _ cl.1 fun z h => (off_iff hk).2 (Or.inl h)
  obtain ⟨z2, h2, e2⟩ := meet _ cl.2 fun z h => (off_iff hk).2 (Or.inr h)
  have Nn : N ∈ 𝓝 (f s) := No.mem_nhds cN
  have ends : ∀ {Q : ℂ → Prop}, (∀ z ∈ Vp, Q z) → (∀ z ∈ Vm, Q z) → ∀ᶠ z in 𝓝 (f s), z ∉ range f → Q z := by
    intro Q a b
    filter_upwards [Nn] with z hzN hn
    exact (split z hzN hn).elim (a z) (b z)
  have im : ∀ {V T : Set ℂ}, Φ '' V ⊆ T → ∀ z ∈ V, Φ z ∈ T := fun h z hz => h ⟨z, hz, rfl⟩
  have uu : ∀ z, z ∈ upSet f → Φ z ∈ upSet k → Same f k Φ z := fun z a b => ⟨fun _ => b, fun _ => a⟩
  have dd : ∀ z, z ∈ downSet f → Φ z ∈ downSet k → Same f k Φ z := fun z a b =>
    ⟨fun e => (not_both hf e a).elim, fun e => (not_both hk e b).elim⟩
  have ud : ∀ z, z ∈ upSet f → Φ z ∈ downSet k → ¬ Same f k Φ z := fun z a b e => not_both hk (e.1 a) b
  have du : ∀ z, z ∈ downSet f → Φ z ∈ upSet k → ¬ Same f k Φ z := fun z a b e => not_both hf (e.2 b) a
  rcases one Vp cp fun z h => ⟨(pp z h).1, offp z (pp z h).2⟩ with a | a <;>
    rcases one Vm cm fun z h => ⟨(pm z h).1, offm z (pm z h).2⟩ with b | b
  · exact (not_both hk (h2.elim (im a z2) (im b z2)) e2).elim
  · rcases pr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (ends (fun z h => uu z (pp z h).2 (im a z h)) fun z h => dd z (pm z h).2 (im b z h))
    · exact Or.inr (ends (fun z h => du z (pp z h).2 (im a z h)) fun z h => ud z (pm z h).2 (im b z h))
  · rcases pr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (ends (fun z h => ud z (pp z h).2 (im a z h)) fun z h => du z (pm z h).2 (im b z h))
    · exact Or.inl (ends (fun z h => dd z (pp z h).2 (im a z h)) fun z h => uu z (pm z h).2 (im b z h))
  · exact (not_both hk e1 (h1.elim (im a z1) (im b z1))).elim

/-- **The sides are carried.** -/
theorem sides_carried (hf : ProperLine f) (hk : ProperLine k) (So : IsOpen S) (Sc : IsPreconnected S) (Φc : ContinuousOn Φ S)
    (Φo : ∀ U ⊆ S, IsOpen U → IsOpen (Φ '' U)) (av : ∀ w ∈ S, w ∈ range f ↔ Φ w ∈ range k)
    (h0 : ∃ w ∈ S, w ∈ upSet f ∧ Φ w ∈ upSet k) : ∀ w ∈ S, w ∈ upSet f ↔ Φ w ∈ upSet k := by
  set G : Set ℂ := {w | ∀ᶠ z in 𝓝 w, z ∉ range f → Same f k Φ z} with hG
  set G' : Set ℂ := {w | ∀ᶠ z in 𝓝 w, z ∉ range f → ¬ Same f k Φ z} with hG'
  have Go : IsOpen G := isOpen_iff_mem_nhds.2 fun w hw => eventually_eventually_nhds.2 hw
  have Go' : IsOpen G' := isOpen_iff_mem_nhds.2 fun w hw => eventually_eventually_nhds.2 hw
  have cov : S ⊆ G ∪ G' := by
    intro w hw
    by_cases h : w ∈ range f
    · obtain ⟨s, rfl⟩ := h
      exact near_on hf hk So Φc Φo av hw
    · exact (near_off hf hk So Φc hw h fun e => h ((av w hw).2 e)).imp (fun a => a.mono fun _ b _ => b) fun a => a.mono fun _ b _ => b
  have dis : ∀ w, w ∈ G → w ∈ G' → False := by
    intro w a b
    have ab := a.and b
    by_cases h : w ∈ range f
    · obtain ⟨z, hz, hu⟩ := mem_closure_iff_nhds.1 (hf.subset_closure_sides h).1 _ ab
      have hn := (off_iff hf).2 (Or.inl hu)
      exact hz.2 hn (hz.1 hn)
    · have := ab.self_of_nhds
      exact this.2 h (this.1 h)
  obtain ⟨w₀, h1, h2, h3⟩ := h0
  have g0 : w₀ ∈ G := by
    rcases cov h1 with h | h
    · exact h
    · exact (h.self_of_nhds ((off_iff hf).2 (Or.inl h2)) ⟨fun _ => h3, fun _ => h2⟩).elim
  intro w hw
  by_cases h : w ∈ range f
  · have h' := (av w hw).1 h
    exact ⟨fun e => ((off_iff hf).2 (Or.inl e) h).elim, fun e => ((off_iff hk).2 (Or.inl e) h').elim⟩
  · have : w ∈ G := by
      by_contra hn
      obtain ⟨z, -, h4, h5⟩ := Sc G G' Go Go' cov ⟨w₀, h1, g0⟩ ⟨w, hw, (cov hw).resolve_left hn⟩
      exact dis z h4 h5
    exact this.self_of_nhds h

/-- Points high over a bounded interval are above a proper line. -/
theorem high (hf : ProperLine f) (m : ℝ) : ∃ H : ℝ, ∀ z : ℂ, z.re ∈ Icc 0 m → H ≤ z.im → z ∈ upSet f := by
  obtain ⟨H, hH⟩ := hf.exists_im_bound 0 m
  refine ⟨H, fun z hz h => hf.mem_upSet_of_ray ?_⟩
  rintro t ht ⟨u, hu⟩
  have h1 : (f u).re = z.re := by rw [hu]; simp
  have h2 : (f u).im = z.im + t := by rw [hu]; simp
  have := (abs_lt.1 (hH u (by rw [h1]; exact hz))).2
  linarith

end IGBlueprint.Lib.N79_1Dme
