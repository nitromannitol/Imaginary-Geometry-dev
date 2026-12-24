import IGBlueprint.Lib.N14_1FinTrcLstOut

/-! # Node 11.4, shutting a gate: the side of a crosscut which touches `0`

`Sd far K c ψ S h`: `ψ` is a chart of the side of the crosscut `K` which touches `0`. When the crosscut does not hide `∞` (`far = false`), `ψ` fixes `∞`; when it
does, `∞` goes to the point `c` of the crosscut. The map `h` on the set `S` of positions gives the place of a real point in the chart; a hidden real point goes to
the place of `c`. `exists_side`: every crosscut has such a chart. `Sd.norm`: the chart can be scaled. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N14_1FinTrcLst IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N6_4Fin (rl)
open IGBlueprint.Lib.N77_3Fin.Sup (rl_of real_rl)

local notation "I" => unitInterval

structure Sd (far : Bool) (K : Set Sph) (c : Sph) (ψ : SphereMap) (S : Set ℝ) (h : ℝ → ℝ) : Prop where
  cht : Cht ψ
  zero : ψ (pt 0) = pt 0
  topF : far = false → ψ pole = pole
  topT : far = true → ψ pole = c
  nop : ∀ x : ℝ, ψ (realPt x) ≠ pole
  off : Disjoint (ψ '' half) K
  bd : ∀ x : ℝ, ψ (realPt x) ∈ half → ψ (realPt x) ∈ K
  miss : ∃ q ∈ half, q ∉ ψ '' closure half
  ord : S.OrdConnected
  org : (0 : ℝ) ∈ S
  mono : MonotoneOn h S
  hzero : h 0 = 0
  inv : ∀ x y : ℝ, ψ (realPt x) = realPt y → y ∈ S ∧ h y = x
  img : ∀ y ∈ S, ψ (realPt (h y)) = realPt y ∨ far = false ∧ ψ (realPt (h y)) = c

theorem closed_img {ψ : SphereMap} (h : Cht ψ) : IsClosed (ψ '' closure half) :=
  (isClosed_closure.isCompact.image_of_continuousOn h.cont).isClosed

theorem closure_img {ψ : SphereMap} (h : Cht ψ) : closure (ψ '' half) = ψ '' closure half :=
  (closure_minimal (image_mono subset_closure) (closed_img h)).antisymm h.cont.image_closure

theorem conn_half : IsPreconnected (half : Set Sph) :=
  (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem img_conn {ψ : SphereMap} (h : Cht ψ) : IsPreconnected (ψ '' half) := conn_half.image _ (h.cont.mono subset_closure)

theorem half_ne : (half : Set Sph).Nonempty := ⟨_, Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩

/-- A connected set off `K` which meets the image of the chart lies in it. -/
theorem stay_in {ψ : SphereMap} (h : Cht ψ) {K C : Set Sph} (hb : ∀ p ∈ closure half, p ∉ half → ψ p ∈ half → ψ p ∈ K) (hC : IsPreconnected C)
    (hCK : C ⊆ half \ K) (hm : (C ∩ ψ '' half).Nonempty) : C ⊆ ψ '' half := by
  refine hC.subset_of_closure_inter_subset h.isOpen_image hm ?_
  rintro _ ⟨h1, h2⟩
  rw [closure_img h] at h1
  obtain ⟨p, hp, rfl⟩ := h1
  by_cases h3 : p ∈ half
  · exact ⟨p, h3, rfl⟩
  · exact absurd (hb p hp h3 (hCK h2).1) (hCK h2).2

theorem comp_of {ψ : SphereMap} (h : Cht ψ) {K : Set Sph} (hb : ∀ p ∈ closure half, p ∉ half → ψ p ∈ half → ψ p ∈ K) (ho : Disjoint (ψ '' half) K) :
    IsComp (half \ K) (ψ '' half) := by
  have h1 : ψ '' half ⊆ half \ K := fun q hq => ⟨by obtain ⟨p, hp, rfl⟩ := hq; exact h.up hp, disjoint_left.1 ho hq⟩
  obtain ⟨p, hp⟩ := half_ne
  have h2 : ψ p ∈ ψ '' half := ⟨p, hp, rfl⟩
  refine ⟨ψ p, h1 h2, ((img_conn h).subset_connectedComponentIn h2 h1).antisymm ?_⟩
  exact stay_in h hb isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ⟨_, mem_connectedComponentIn (h1 h2), h2⟩

theorem miss_of {F : Set Sph} (hF : IsClosed F) {q : Sph} (hq : q ∈ closure half) (h : q ∉ F) : ∃ q' ∈ half, q' ∉ F := by
  obtain ⟨q', h1, h2⟩ := mem_closure_iff.1 hq Fᶜ hF.isOpen_compl h
  exact ⟨q', h2, h1⟩

/-- A chart without the value `∞` which is real on an interval is increasing there. -/
theorem strict {ψ : SphereMap} (h : Cht ψ) (hn : pole ∉ ψ '' closure half) {J : Set ℝ} (hJ : J.OrdConnected) (hr : ∀ x ∈ J, ∃ y, ψ (realPt x) = realPt y) :
    Continuous (rl ψ) ∧ StrictMonoOn (rl ψ) J := by
  have hnp : ∀ z : ℂ, 0 ≤ z.im → ψ (pt z) ≠ pole := fun z hz e => hn ⟨_, N4_5.pt_mem_closure_half hz, e⟩
  have hcc : ContinuousOn (localCoord ψ) {z : ℂ | 0 ≤ z.im} := by
    have h1 : ContinuousOn (fun z : ℂ => ψ (pt z)) {z : ℂ | 0 ≤ z.im} :=
      h.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
    intro z hz
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => ψ (pt z)) (N4_5.continuousAt_value (hnp z hz)) (h1 z hz)
  have hc : Continuous (rl ψ) :=
    Complex.continuous_re.comp (hcc.comp_continuous Complex.continuous_ofReal fun x => show 0 ≤ (x : ℂ).im by simp)
  refine ⟨hc, fun x hx y hy hxy => ?_⟩
  have h1 : StrictMonoOn (fun t : ℝ => (localCoord ψ (t : ℂ)).re) (Ioo x y) := N6_4Fin.strictMono_of h.diff h.injH h.mapsH hcc fun t ht => by
    obtain ⟨v, hv⟩ := hr t (hJ.out hx hy (Ioo_subset_Icc_self ht))
    show (value (ψ (realPt t))).im = 0
    rw [hv]; exact Complex.ofReal_im v
  obtain ⟨m, m1, m2⟩ := exists_between hxy
  obtain ⟨m', m3, m4⟩ := exists_between m2
  have c1 : rl ψ x ≤ rl ψ m := by
    refine le_of_tendsto (show Tendsto (rl ψ) (𝓝[>] x) (𝓝 (rl ψ x)) from hc.continuousAt.continuousWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsGT m1] with t ht
    exact (h1 ⟨ht.1, ht.2.trans m2⟩ ⟨m1, m2⟩ ht.2).le
  have c2 : rl ψ m' ≤ rl ψ y := by
    refine ge_of_tendsto (show Tendsto (rl ψ) (𝓝[<] y) (𝓝 (rl ψ y)) from hc.continuousAt.continuousWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsLT m4] with t ht
    exact (h1 ⟨m1.trans m3, m4⟩ ⟨(m1.trans m3).trans ht.1, ht.2⟩ ht.1).le
  exact c1.trans_lt ((h1 ⟨m1, m2⟩ ⟨m1.trans m3, m4⟩ m3).trans_le c2)

/-- A crosscut, with its two ends on the line. -/
structure Cr (κ : ℝ → ℂ) (a b : ℝ) : Prop where
  cont : ContinuousOn κ I
  inj : InjOn κ I
  zero : κ 0 = a
  one : κ 1 = b
  up : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (κ t).im

theorem Cr.rev {κ : ℝ → ℂ} {a b : ℝ} (h : Cr κ a b) : Cr (fun t => κ (1 - t)) b a where
  cont := h.cont.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  inj := fun s hs t ht e => by
    have := h.inj ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ e
    linarith
  zero := by simp only [sub_zero]; exact h.one
  one := by simp only [sub_self]; exact h.zero
  up := fun t ht => h.up _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem rev_image (κ : ℝ → ℂ) : (fun t => κ (1 - t)) '' I = κ '' I := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

/-- The crosscut does not hide `∞`. -/
theorem side_near {κ : ℝ → ℂ} {b c : ℝ} (hκ : Cr κ b c) (hbc : (0 < c ∧ c < b) ∨ (b < c ∧ c < 0)) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ S h, Sd false (pt '' (κ '' I)) (pt (κ t₀)) ψ S h := by
  classical
  obtain ⟨ψ, g, O⟩ := exists_out hκ.cont hκ.inj hκ.zero hκ.one hκ.up hbc
  set lo := min b c with hlo
  set hi := max b c with hhi
  set K := pt '' (κ '' I) with hK
  have hlt : lo < hi := by rcases hbc with h | h <;> [exact min_lt_max.2 h.2.ne'; exact min_lt_max.2 h.1.ne]
  have h00 : (0 : ℝ) ∉ Ioo lo hi := by
    rintro ⟨h3, h4⟩
    rcases hbc with h | h
    · rw [hlo, min_eq_right h.2.le] at h3; linarith [h.1]
    · rw [hhi, max_eq_right h.1.le] at h4; linarith [h.2]
  have nlo : lo ∉ Ioo lo hi := fun h => lt_irrefl _ h.1
  have nhi : hi ∉ Ioo lo hi := fun h => lt_irrefl _ h.2
  have t0I : t₀ ∈ I := ⟨ht.1.le, ht.2.le⟩
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have ch : pt (κ t₀) ∈ half := ⟨_, hκ.up t₀ ht, rfl⟩
  have eb : pt (κ 0) = realPt b := by rw [hκ.zero]; rfl
  have ec : pt (κ 1) = realPt c := by rw [hκ.one]; rfl
  have loK : realPt lo = pt (κ 0) ∨ realPt lo = pt (κ 1) := by rcases min_choice b c with h | h <;> rw [hlo, h, eb, ec] <;> simp
  have hends : (realPt lo = pt (κ 0) ∧ realPt hi = pt (κ 1)) ∨ (realPt lo = pt (κ 1) ∧ realPt hi = pt (κ 0)) := by
    rcases le_total b c with h | h
    · rw [hlo, hhi, min_eq_left h, max_eq_right h, eb, ec]; exact .inl ⟨rfl, rfl⟩
    · rw [hlo, hhi, min_eq_right h, max_eq_left h, eb, ec]; exact .inr ⟨rfl, rfl⟩
  have ek : ∀ x ∈ Icc (g lo) (g hi), ψ (realPt x) ∈ K := fun x hx => by
    rcases hx.1.eq_or_lt with h1 | h1
    · rw [← h1, O.eq _ nlo]
      rcases hends with h | h <;> rw [h.1] <;> [exact ⟨_, ⟨0, i0, rfl⟩, rfl⟩; exact ⟨_, ⟨1, i1, rfl⟩, rfl⟩]
    rcases hx.2.eq_or_lt with h2 | h2
    · rw [h2, O.eq _ nhi]
      rcases hends with h | h <;> rw [h.2] <;> [exact ⟨_, ⟨1, i1, rfl⟩, rfl⟩; exact ⟨_, ⟨0, i0, rfl⟩, rfl⟩]
    · exact (O.cut x ⟨h1, h2⟩).1
  -- the chosen point of the crosscut is reached
  obtain ⟨xc, hxc, exc⟩ : ∃ x ∈ Icc (g lo) (g hi), ψ (realPt x) = pt (κ t₀) := by
    have cr : Continuous fun x : ℝ => ψ (realPt x) :=
      O.cht.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_closed
    have cK : ∀ u v : ℝ, Icc u v ⊆ I → IsClosed (pt '' (κ '' Icc u v)) := fun u v h =>
      ((isCompact_Icc.image_of_continuousOn (hκ.cont.mono h)).image OnePoint.continuous_coe).isClosed
    have s1 : Icc 0 t₀ ⊆ I := Icc_subset_Icc le_rfl ht.2.le
    have s2 : Icc t₀ 1 ⊆ I := Icc_subset_Icc ht.1.le le_rfl
    have hP : IsPreconnected ((fun x : ℝ => ψ (realPt x)) '' Icc (g lo) (g hi)) := isPreconnected_Icc.image _ cr.continuousOn
    have hg : g lo ≤ g hi := O.mono hlt.le
    have p1 : realPt lo ∈ (fun x : ℝ => ψ (realPt x)) '' Icc (g lo) (g hi) := ⟨_, ⟨le_rfl, hg⟩, O.eq _ nlo⟩
    have p2 : realPt hi ∈ (fun x : ℝ => ψ (realPt x)) '' Icc (g lo) (g hi) := ⟨_, ⟨hg, le_rfl⟩, O.eq _ nhi⟩
    have m0 : pt (κ 0) ∈ pt '' (κ '' Icc 0 t₀) := ⟨_, ⟨0, ⟨le_rfl, ht.1.le⟩, rfl⟩, rfl⟩
    have m1 : pt (κ 1) ∈ pt '' (κ '' Icc t₀ 1) := ⟨_, ⟨1, ⟨ht.2.le, le_rfl⟩, rfl⟩, rfl⟩
    have ne : ((fun x : ℝ => ψ (realPt x)) '' Icc (g lo) (g hi) ∩ pt '' (κ '' Icc 0 t₀)).Nonempty ∧
        ((fun x : ℝ => ψ (realPt x)) '' Icc (g lo) (g hi) ∩ pt '' (κ '' Icc t₀ 1)).Nonempty := by
      rcases hends with h | h
      · exact ⟨⟨_, p1, by rw [h.1]; exact m0⟩, ⟨_, p2, by rw [h.2]; exact m1⟩⟩
      · exact ⟨⟨_, p2, by rw [h.2]; exact m0⟩, ⟨_, p1, by rw [h.1]; exact m1⟩⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, ⟨_, ⟨u, hu, rfl⟩, e1⟩, ⟨_, ⟨v, hv, rfl⟩, e2⟩⟩ := isPreconnected_closed_iff.1 hP _ _ (cK _ _ s1) (cK _ _ s2) (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, ⟨t, ht', rfl⟩, e⟩ := ek x hx
      rcases le_total t t₀ with h | h
      · exact .inl ⟨_, ⟨t, ⟨ht'.1, h⟩, rfl⟩, e⟩
      · exact .inr ⟨_, ⟨t, ⟨h, ht'.2⟩, rfl⟩, e⟩) ne.1 ne.2
    have h1 : u = v := hκ.inj (s1 hu) (s2 hv) (OnePoint.coe_injective (e1.trans e2.symm))
    have h2 : u = t₀ := le_antisymm hu.2 (h1 ▸ hv.1)
    exact ⟨x, hx, by rw [← h2]; exact e1.symm⟩
  have inv1 : ∀ x y : ℝ, ψ (realPt x) = realPt y → y ∉ Ioo lo hi ∧ g y = x := fun x y e => by
    have h1 : y ∉ Ioo lo hi := fun h => O.miss y h ⟨_, real_closed x, e⟩
    exact ⟨h1, real_inj (O.cht.inj (real_closed _) (real_closed _) ((O.eq y h1).trans e.symm))⟩
  refine ⟨ψ, univ, fun y => if y ∈ Ioo lo hi then xc else g y, ⟨O.cht, O.zero, fun _ => O.top, fun h => absurd h (by simp), fun x e => ?_, O.off, fun x hx => ?_,
    ?_, ordConnected_univ, mem_univ _, fun y _ y' _ hy => ?_, ?_, fun x y e => ⟨mem_univ _, ?_⟩, fun y _ => ?_⟩⟩
  · exact real_pole x (O.cht.inj (real_closed _) pole_closed (e.trans O.top.symm))
  · by_cases h : x ∈ Ioo (g lo) (g hi)
    · exact (O.cut x h).1
    · obtain ⟨y, -, e⟩ := O.real x h
      rw [e] at hx; exact absurd hx (real_not y)
  · obtain ⟨m, h1, h2⟩ := exists_between hlt
    exact miss_of (closed_img O.cht) (real_closed m) (O.miss m ⟨h1, h2⟩)
  · show (if y ∈ Ioo lo hi then xc else g y) ≤ if y' ∈ Ioo lo hi then xc else g y'
    by_cases h1 : y ∈ Ioo lo hi <;> by_cases h2 : y' ∈ Ioo lo hi
    · rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact hxc.2.trans (O.mono (not_lt.1 fun h => h2 ⟨h1.1.trans_le hy, h⟩))
    · rw [ite_eq_right h1, ite_eq_left h2]
      exact (O.mono (not_lt.1 fun h => h1 ⟨h, hy.trans_lt h2.2⟩)).trans hxc.1
    · rw [ite_eq_right h1, ite_eq_right h2]; exact O.mono hy
  · show (if (0 : ℝ) ∈ Ioo lo hi then xc else g 0) = 0
    rw [ite_eq_right h00, O.org]
  · show (if y ∈ Ioo lo hi then xc else g y) = x
    rw [ite_eq_right (inv1 x y e).1, (inv1 x y e).2]
  · show ψ (realPt (if y ∈ Ioo lo hi then xc else g y)) = _ ∨ _ ∧ ψ (realPt (if y ∈ Ioo lo hi then xc else g y)) = _
    by_cases h1 : y ∈ Ioo lo hi
    · rw [ite_eq_left h1]; exact .inr ⟨rfl, exc⟩
    · rw [ite_eq_right h1]; exact .inl (O.eq y h1)

/-- The crosscut hides `∞`. -/
theorem side_far {κ : ℝ → ℂ} {a b : ℝ} (hκ : Cr κ a b) (hab : a * b < 0) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ S h, Sd true (pt '' (κ '' I)) (pt (κ t₀)) ψ S h := by
  classical
  obtain ⟨m, s, -, hm, m0, mct, -, -, mnp, mbk⟩ := crosscut_chart (κ := κ) ⟨hκ.cont, hκ.inj, hκ.zero, hκ.one, hκ.up, hab⟩
  set K := pt '' (κ '' I) with hK
  have ch : pt (κ t₀) ∈ half := ⟨_, hκ.up t₀ ht, rfl⟩
  obtain ⟨_, ⟨xc, hxc, rfl⟩, exc⟩ : pt (κ t₀) ∈ m '' Ct := by rw [mct]; exact ⟨_, ⟨t₀, ⟨ht.1.le, ht.2.le⟩, rfl⟩, rfl⟩
  have hx1 : |xc| < 1 := by
    by_contra h
    exact hm.bank xc (not_lt.1 h) (by rw [exc]; exact ch)
  obtain ⟨x1, x2⟩ := abs_lt.1 hx1
  set N := mo 1 xc 0 with hN
  have cN : Cht N := mo_cht one_pos xc 0
  set ψ : SphereMap := m ∘ N with hψ
  have cψ : Cht ψ := hm.cht.comp cN
  have Nx : ∀ {x : ℝ}, x ≠ 0 → N (realPt x) = realPt (xc - 1 / x) := fun {x} hx => by
    rw [hN, mo_real _ _ _ (by rwa [add_zero]), add_zero]
  have N0 : N (pt 0) = pole := by have := mo_ne 1 xc 0; rwa [neg_zero, real_zero] at this
  have ψ0 : ψ (pt 0) = pt 0 := by show m (N (pt 0)) = _; rw [N0, m0]
  have ψp : ψ pole = pt (κ t₀) := by show m (N pole) = _; rw [hN, mo_pole, exc]
  have him : ψ '' closure half = m '' closure half := by rw [hψ, image_comp, hN, mo_image one_pos]
  have hnp : pole ∉ ψ '' closure half := by rw [him]; exact mnp
  set J : Set ℝ := {x | x * (xc - 1) ≤ 1 ∧ x * (xc + 1) ≤ 1} with hJ
  have hJo : J.OrdConnected := ⟨fun x hx y hy z hz => ⟨by nlinarith [hx.1, hy.1, hz.1, hz.2], by nlinarith [hx.2, hy.2, hz.1, hz.2]⟩⟩
  have hJ1 : ∀ x, x ≠ 0 → (x ∈ J ↔ 1 ≤ |xc - 1 / x|) := fun x hx => by
    have e : x * (1 / x) = 1 := mul_one_div_cancel hx
    set u := 1 / x with hu
    rcases lt_or_gt_of_ne hx with h | h
    · have hu0 : u < 0 := one_div_neg.2 h
      constructor
      · rintro ⟨h1, -⟩
        refine le_abs.2 (.inl ?_)
        by_contra h3
        nlinarith
      · intro h1
        rcases le_abs.1 h1 with h2 | h2
        · exact ⟨by nlinarith, by nlinarith⟩
        · linarith
    · have hu0 : 0 < u := one_div_pos.2 h
      constructor
      · rintro ⟨-, h1⟩
        refine le_abs.2 (.inr ?_)
        by_contra h3
        nlinarith
      · intro h1
        rcases le_abs.1 h1 with h2 | h2
        · linarith
        · exact ⟨by nlinarith, by nlinarith⟩
  have j0 : (0 : ℝ) ∈ J := ⟨by simp, by simp⟩
  have hin : ∀ x, x ∉ J → ψ (realPt x) ∈ half ∩ K := fun x hx => by
    have hx0 : x ≠ 0 := fun e => hx (e ▸ j0)
    have h1 : |xc - 1 / x| < 1 := not_le.1 fun h => hx ((hJ1 x hx0).2 h)
    show m (N (realPt x)) ∈ _
    rw [Nx hx0]
    exact ⟨hm.cut _ h1, by rw [← mct]; exact ⟨_, ⟨_, abs_le.1 h1.le, rfl⟩, rfl⟩⟩
  have hre : ∀ x ∈ J, ∃ y, ψ (realPt x) = realPt y := fun x hx => by
    by_cases hx0 : x = 0
    · exact ⟨0, by rw [hx0, real_zero, ψ0]⟩
    · obtain ⟨y, -, e⟩ := mbk _ ((hJ1 x hx0).1 hx)
      exact ⟨y, by show m (N (realPt x)) = _; rw [Nx hx0, e]⟩
  obtain ⟨rc, rs⟩ := strict cψ hnp hJo hre
  have e0 : rl ψ 0 = 0 := rl_of (by rw [real_zero, ψ0])
  set S := rl ψ '' J with hS
  have hl : ∀ x ∈ J, Function.invFunOn (rl ψ) J (rl ψ x) = x := fun x hx => rs.injOn.leftInvOn_invFunOn hx
  have inv1 : ∀ x y : ℝ, ψ (realPt x) = realPt y → x ∈ J ∧ rl ψ x = y := fun x y e => by
    refine ⟨?_, rl_of e⟩
    by_contra h
    exact real_not y (e ▸ (hin x h).1)
  refine ⟨ψ, S, Function.invFunOn (rl ψ) J, ⟨cψ, ψ0, fun h => absurd h (by simp), fun _ => ψp, fun x e => hnp ⟨_, real_closed x, e⟩, ?_, fun x hx => ?_,
    ?_, ?_, ⟨0, j0, e0⟩, ?_, ?_, fun x y e => ?_, ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ h2
    rw [← mct] at h2
    exact Ct_not ((hm.mem_ct (cN.maps (subset_closure hq))).1 h2) (cN.up hq)
  · by_cases h : x ∈ J
    · obtain ⟨y, e⟩ := hre x h
      rw [e] at hx; exact absurd hx (real_not y)
    · exact (hin x h).2
  · exact miss_of (closed_img cψ) pole_closed hnp
  · exact (hJo.isPreconnected.image _ rc.continuousOn).ordConnected
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    rw [hl x hx, hl x' hx']
    exact (rs.le_iff_le hx hx').1 h
  · have := hl 0 j0; rwa [e0] at this
  · obtain ⟨h1, h2⟩ := inv1 x y e
    exact ⟨⟨x, h1, h2⟩, by rw [← h2]; exact hl x h1⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hl x hx]; exact .inl (real_rl (hre x hx))

/-- **Every crosscut has a chart of the side which touches `0`.** -/
theorem exists_side {far : Bool} {κ : ℝ → ℂ} {a b : ℝ} (hκ : Cr κ a b) (hF : far = false → 0 < a * b) (hT : far = true → a * b < 0) {t₀ : ℝ}
    (ht : t₀ ∈ Ioo (0 : ℝ) 1) : ∃ ψ S h, Sd far (pt '' (κ '' I)) (pt (κ t₀)) ψ S h := by
  cases far
  · have h0 := hF rfl
    have hne : a ≠ b := fun e => by
      have h1 : κ 0 = κ 1 := by rw [hκ.zero, hκ.one, e]
      exact zero_ne_one (hκ.inj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h1)
    have go : ∀ {κ' : ℝ → ℂ} {a b : ℝ}, Cr κ' a b → |b| < |a| → 0 < a * b → ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
        ∃ ψ S h, Sd false (pt '' (κ' '' I)) (pt (κ' t)) ψ S h := by
      intro κ' a b hκ' h1 h2 t ht'
      refine side_near hκ' ?_ ht'
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [abs_of_pos h3, abs_of_pos h4] at h1; exact .inl ⟨h4, h1⟩
      · rw [abs_of_neg h3, abs_of_neg h4] at h1; exact .inr ⟨by linarith, h4⟩
    rcases lt_trichotomy |a| |b| with h | h | h
    · obtain ⟨ψ, S, g, H⟩ := go hκ.rev h (by rwa [mul_comm]) (t := 1 - t₀) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [rev_image, sub_sub_cancel] at H
      exact ⟨ψ, S, g, H⟩
    · rcases abs_eq_abs.1 h with h1 | h1
      · exact absurd h1 hne
      · rw [h1] at h0; nlinarith [mul_self_nonneg b]
    · exact go hκ h h0 ht
  · exact side_far hκ (hT rfl) ht

variable {far : Bool} {K : Set Sph} {c : Sph} {ψ : SphereMap} {S : Set ℝ} {h : ℝ → ℝ}

theorem Sd.bdry (H : Sd far K c ψ S h) (hc : c ∈ K) : ∀ p ∈ closure half, p ∉ half → ψ p ∈ half → ψ p ∈ K := fun p hp hn hm => by
  rcases half_cases hp with h1 | rfl | ⟨x, rfl⟩
  · exact absurd h1 hn
  · cases far
    · rw [H.topF rfl] at hm; exact absurd hm pole_not
    · rw [H.topT rfl]; exact hc
  · exact H.bd x hm

theorem Sd.comp (H : Sd far K c ψ S h) (hc : c ∈ K) : IsComp (half \ K) (ψ '' half) := comp_of H.cht (H.bdry hc) H.off

/-- **The chart can be scaled**, so that a given point has its preimage on the unit circle. -/
theorem Sd.norm (H : Sd far K c ψ S h) {q : Sph} (hq : q ∈ ψ '' half) : ∃ ψ' h', Sd far K c ψ' S h' ∧ ψ' '' half = ψ '' half ∧
    ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ ψ' (pt p) = q := by
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hq
  have hz' : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun e => by rw [e] at hz'; simp at hz'
  set r := ‖z‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 hz0
  set A := N17_2Chart.aff r 0 with hA
  have cA : Cht A := (N7_3Fin.Emb.aff r0 0).cht
  have Apt : ∀ w : ℂ, A (pt w) = pt (r * w) := fun w => by rw [hA, N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero]
  have Ar : ∀ x : ℝ, A (realPt x) = realPt (r * x) := fun x => by
    show A (pt x) = pt ((r * x : ℝ) : ℂ)
    rw [Apt, Complex.ofReal_mul]
  have Ap : A pole = pole := rfl
  have A0 : A (pt 0) = pt 0 := by rw [Apt, mul_zero]
  have im1 : A '' half = half := by
    refine cA.up.image_subset.antisymm ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨pt ((r⁻¹ : ℝ) * w), ⟨_, ?_, rfl⟩, ?_⟩
    · show 0 < (((r⁻¹ : ℝ) : ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos (inv_pos.2 r0) hw
    · rw [Apt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ r0.ne', Complex.ofReal_one, one_mul]
  have im2 : (ψ ∘ A) '' half = ψ '' half := by rw [image_comp, im1]
  have cc : Cht (ψ ∘ A) := H.cht.comp cA
  refine ⟨ψ ∘ A, fun y => h y / r, ⟨cc, by show ψ (A _) = _; rw [A0, H.zero], fun e => by show ψ (A _) = _; rw [Ap, H.topF e],
    fun e => by show ψ (A _) = _; rw [Ap, H.topT e], fun x => by show ψ (A _) ≠ _; rw [Ar]; exact H.nop _, by rw [im2]; exact H.off,
    fun x => by show ψ (A _) ∈ _ → ψ (A _) ∈ _; rw [Ar]; exact H.bd _, ?_, H.ord, H.org, fun y hy y' hy' e => ?_, by show h 0 / r = 0; rw [H.hzero, zero_div],
    fun x y e => ?_, fun y hy => ?_⟩, im2, z / r, ?_, ?_, ?_⟩
  · rw [← closure_img cc, im2, closure_img H.cht]; exact H.miss
  · exact div_le_div_of_nonneg_right (H.mono hy hy' e) r0.le
  · have e' : ψ (realPt (r * x)) = realPt y := by rw [← Ar]; exact e
    obtain ⟨h1, h2⟩ := H.inv _ _ e'
    exact ⟨h1, by show h y / r = x; rw [h2, mul_div_cancel_left₀ _ r0.ne']⟩
  · show ψ (A _) = _ ∨ _ ∧ ψ (A _) = _
    rw [Ar, mul_div_cancel₀ _ r0.ne']; exact H.img y hy
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r0.le, ← hr, div_self r0.ne']
  · rw [Complex.div_ofReal_im]; exact div_pos hz' r0
  · show ψ (A _) = _
    rw [Apt, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 r0.ne')]

end IGBlueprint.Lib.N11_4Sqa
