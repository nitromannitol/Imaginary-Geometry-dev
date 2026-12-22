import IGBlueprint.Lib.N7_4FinW

/-!
# Node 7.4: the region beyond both lines, seen from the two orders

`far_common`: two charts that send the far part of the ray `s` to this ray reach a common remote point.
`rgn_in`, `rgn_out`: the region beyond the first line and a stage in its pocket, and the region beyond a
stage and the first line drawn beyond it, are cut out by the same closed set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Fit Side1 Stop Trav closed_cases realPt_mem realPt_inj sign_ne sign_opp realPt_zero
  shut realPt_not_half)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {F G : SphereMap}

/-- The far part of the ray `s` goes to the ray `s`. -/
def Far (s : Side) (F : SphereMap) : Prop := ∃ c : ℝ, ∀ y : ℝ, c < s.sign * y → F (realPt y) ∈ s.physicalRay

theorem Far.escapes (h : Far s F) (hF : Emb F) (C : ℝ) :
    ∃ c : ℝ, ∀ y : ℝ, c < s.sign * y → ∃ v, F (realPt y) = realPt v ∧ C < s.sign * v := by
  obtain ⟨c, hc⟩ := h
  have hK : IsCompact (realPt '' Icc (-|C|) |C|) :=
    isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hp : pole ∉ realPt '' Icc (-|C|) |C| := by
    rintro ⟨x, -, hx⟩; exact OnePoint.coe_ne_infty _ hx
  have h1 : ∀ᶠ p in 𝓝[closure half] pole, F p ∈ (realPt '' Icc (-|C|) |C|)ᶜ := by
    refine (hF.cont pole N17_2Chart.pole_mem).tendsto.eventually ?_
    rw [hF.inf]
    exact hK.isClosed.isOpen_compl.mem_nhds hp
  have h2 : ∃ d : ℝ, ∀ y : ℝ, d < |y| → F (realPt y) ∉ realPt '' Icc (-|C|) |C| := by
    by_contra hcon
    push Not at hcon
    choose y hy hy' using fun n : ℕ => hcon n
    have h3 : Tendsto (fun n => |y n|) atTop atTop :=
      tendsto_atTop_mono (fun n => (hy n).le) tendsto_natCast_atTop_atTop
    have h4 : Tendsto (fun n => realPt (y n)) atTop (𝓝[closure half] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_real_pole h3, Eventually.of_forall fun n => realPt_mem _⟩
    obtain ⟨n, hn⟩ := (h4.eventually h1).exists
    exact hn (hy' n)
  obtain ⟨d, hd⟩ := h2
  refine ⟨max c d, fun y hy => ?_⟩
  obtain ⟨v, hv, hv'⟩ := real_mem (hc y ((le_max_left _ _).trans_lt hy))
  refine ⟨v, hv', ?_⟩
  by_contra hC
  have h5 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  have h6 : |y| = |s.sign * y| := by rw [abs_mul, h5, one_mul]
  refine hd y (((le_max_right _ _).trans_lt hy).trans_le (h6 ▸ le_abs_self _)) ⟨v, abs_le.1 ?_, hv'.symm⟩
  have h7 : |v| = |s.sign * v| := by rw [abs_mul, h5, one_mul]
  rw [h7, abs_of_pos hv]
  exact (not_lt.1 hC).trans (le_abs_self C)

theorem Far.comp (h : Far s F) (hG : Emb G) (h' : Far s G) : Far s (F ∘ G) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'.escapes hG c
  refine ⟨c', fun y hy => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hc' y hy
  show F (G (realPt y)) ∈ _
  rw [hv]
  exact hc v hv'

theorem far_aff (o : ℝ) : Far s (aff 1 o) := ⟨-(s.sign * o), fun y hy => by
  rw [aff_real]
  refine ⟨y + o, ?_, rfl⟩
  show 0 < s.sign * (y + o)
  linarith [mul_add s.sign y o]⟩

/-- **A common remote point.** -/
theorem far_common (hF : Emb F) (hG : Emb G) (h : Far s F) (h' : Far s G) (C : ℝ) :
    ∃ x y v, C < s.sign * v ∧ F (realPt x) = realPt v ∧ G (realPt y) = realPt v := by
  have key : ∀ {F : SphereMap}, Emb F → Far s F → ∃ B : ℝ, ∀ T, B < T → ∃ x, F (realPt x) = realPt (s.sign * T) := by
    intro F hF h
    obtain ⟨c, hc⟩ := h.escapes hF 0
    let g : ℝ → ℝ := fun t => s.sign * rv F (s.sign * t)
    have hg : Continuous g := continuous_iff_continuousAt.2 fun t => by
      have h4 : ContinuousAt (fun t : ℝ => s.sign * t) t := (continuous_const.mul continuous_id).continuousAt
      exact continuousAt_const.mul (ContinuousAt.comp (f := fun t : ℝ => s.sign * t) (rv_cont hF _) h4)
    have es : ∀ t : ℝ, s.sign * (s.sign * t) = t := fun t => by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
    refine ⟨g (c + 1), fun T hT => ?_⟩
    obtain ⟨d, hd⟩ := h.escapes hF T
    set u := max (c + 1) (d + 1) with hu
    have h1 : T < g u := by
      obtain ⟨v, hv, hv'⟩ := hd (s.sign * u) (by rw [es]; linarith [le_max_right (c + 1) (d + 1)])
      show T < s.sign * rv F (s.sign * u)
      rwa [rv_of hv]
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo (le_max_left (c + 1) (d + 1)) hg.continuousOn ⟨hT, h1⟩
    refine ⟨s.sign * t, ?_⟩
    obtain ⟨v, hv, -⟩ := hc (s.sign * t) (by rw [es]; linarith [ht.1])
    rw [hv, ← ht']
    show _ = realPt (s.sign * (s.sign * rv F (s.sign * t)))
    rw [es, rv_of hv]
  obtain ⟨B, hB⟩ := key hF h
  obtain ⟨B', hB'⟩ := key hG h'
  set T := max C (max B B') + 1 with hT
  have h1 : C < T := by linarith [le_max_left C (max B B')]
  have h2 : B < T := by linarith [le_max_right C (max B B'), le_max_left B B']
  have h3 : B' < T := by linarith [le_max_right C (max B B'), le_max_right B B']
  obtain ⟨x, hx⟩ := hB T h2
  obtain ⟨y, hy⟩ := hB' T h3
  exact ⟨x, y, _, by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact h1, hx, hy⟩

/-- The chart after a stopped chain is real on the ray `s`. -/
theorem far_stop {W : ℝ → ℝ} {t x : ℝ} {A : Set ℂ} {P : Curve} (h : Stop s W t A F x P) : Far s F :=
  ⟨0, fun y hy => by
    obtain ⟨z, hz, -, -, hz'⟩ := h.side_val hy
    exact ⟨z, h.lnd.pos.trans hz, hz'.symm⟩⟩

/-- The chart of the pocket on the ray `s`. -/
theorem pk_ray {m : Curve} (hm : Line m) (hg : m ∈ Gd s) {x : ℝ} (hx : 0 < s.sign * x) :
    (pk s m).chart (realPt x) = realPt ((pk s m).atReal x) ∧ 0 < s.sign * (pk s m).atReal x := by
  have h := side1_pk hm hg
  have h1 : (pk s m).chart (realPt x) ∈ s.physicalRay := by
    have h2 := h.base
    rw [Pocket.base, bank, pk_side h, opp_opp] at h2
    rw [← h2]
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨v, hv, hv'⟩ := real_mem h1
  have h3 : (pk s m).atReal x = v := by
    show (value ((pk s m).chart (realPt x))).re = v
    rw [hv']; rfl
  rw [h3]
  exact ⟨hv', hv⟩

theorem far_pkc {m : Curve} (hm : Line m) (hg : m ∈ Gd s) {x₀ : ℝ}
    (hx : (pk s m).chart (realPt x₀) = realPt e) : Far s (pkc s e m) := by
  have h1 : Far s (pk s m).chart := ⟨0, fun y hy => by
    obtain ⟨h1, h2⟩ := pk_ray hm hg hy
    rw [h1]; exact ⟨_, h2, rfl⟩⟩
  obtain ⟨c, hc⟩ := h1.comp (Emb.aff one_pos x₀) (far_aff x₀)
  refine ⟨c, fun y hy => ?_⟩
  rw [pkc_eq hm hg hx (realPt_mem _)]
  exact hc y hy

/-- The launch point seen from the pocket. -/
theorem exists_root {m : Curve} (hm : Line m) (hg : m ∈ Gd s) (he : 0 ≤ s.sign * e) :
    ∃ x₀, 0 ≤ s.sign * x₀ ∧ (pk s m).chart (realPt x₀) = realPt e := by
  have h : realPt e ∈ (pk s m).chart '' shut s.opp := by
    rw [(side1_pk hm hg).shut_image]
    exact ⟨e, by show s.opp.sign * e ≤ 0; rw [sign_opp]; linarith, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, h1⟩ := h
  have h2 : s.opp.sign * x ≤ 0 := hx
  rw [sign_opp] at h2
  exact ⟨x, by linarith, h1⟩

/-- The height `h` at the boundary point `q` of the region beyond the chord `m` and the piece `Y`. -/
def Bdy (k : ℝ) (s : Side) (w : Word) (m Y : Curve) (q : Sph) (h : ℝ) : Prop :=
  (q ∈ Y.trace ∧ h = -(s.sign * lam k)) ∨ (q ∉ Y.trace ∧ q ∈ m.trace ∧ h = s.sign * lam k + hh k s) ∨
    (q ∉ Y.trace ∧ q ∉ m.trace ∧ ∃ v, q = realPt v ∧ h = w.heights k v + hh k s)

theorem Bdy.unique {m Y : Curve} {q : Sph} {h h' : ℝ} (h1 : Bdy k s w m Y q h) (h2 : Bdy k s w m Y q h') :
    h = h' := by
  rcases h1 with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, v, c, d⟩ <;> rcases h2 with ⟨a', b'⟩ | ⟨a', b', c'⟩ | ⟨a', b', v', c', d'⟩
  · rw [b, b']
  · exact absurd a a'
  · exact absurd a a'
  · exact absurd a' a
  · rw [c, c']
  · exact absurd b b'
  · exact absurd a' a
  · exact absurd b' b
  · rw [c] at c'
    rw [d, d', realPt_inj c']

/-- **The region beyond the first line and a stage in its pocket.** -/
theorem rgn_in (hk : 0 < k) {m : Curve} (hm : Line m) (hg : m ∈ Gd s) {x₀ : ℝ}
    (hx : (pk s m).chart (realPt x₀) = realPt e) {a : Stage} (hF : Fit s (wdOf k (hin k s w m) x₀) a)
    (hl : a.life ≠ ⊤) :
    Rgn (pkc s e m ∘ a.zipChart a.life.toNNReal) (m.trace ∪ (a.path.map (pkc s e m)).trace) ∧
      Far s (pkc s e m ∘ a.zipChart a.life.toNNReal) ∧
      (pkc s e m ∘ a.zipChart a.life.toNNReal) (pt 0) = (a.path.map (pkc s e m)).finish ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, Bdy k s w m (a.path.map (pkc s e m))
        ((pkc s e m ∘ a.zipChart a.life.toNNReal) (realPt y))
        ((a.reword (wdOf k (hin k s w m) x₀) a.life.toNNReal).heights k y) := by
  obtain ⟨x, hX, hrw, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
  set ζ := a.zipChart a.life.toNNReal with hζ
  have hE := pkc_emb hm hg hx
  have hT := hX.trav
  have hS := side1_pk hm hg
  obtain ⟨-, f1, f2⟩ := N7_3Fin.map_facts hT.walk.sub hE.cont
  have hY : ∀ p ∈ closure half, pkc s e m p ∈ (a.path.map (pkc s e m)).trace → p ∈ a.path.trace := by
    intro p hp h
    rw [f2] at h
    obtain ⟨p', hp', h'⟩ := h
    rwa [← hE.inj (hT.walk.sub hp') hp h']
  have hch : ∀ y : ℝ, pkc s e m (realPt y) = (pk s m).chart (realPt (y + x₀)) := fun y => by
    rw [pkc_eq hm hg hx (realPt_mem y)]
    show (pk s m).chart (aff 1 x₀ (realPt y)) = _
    rw [aff_real]
  -- boundary points of the chart after the stage
  have hreal : ∀ y : ℝ, ζ (realPt y) ∈ a.path.trace ∨ ∃ z, ζ (realPt y) = realPt z := by
    intro y
    rcases closed_cases (hT.emb.maps (realPt_mem y)) with h | h | h
    · exact .inl (hX.boundary (realPt_mem y) (realPt_not_half y) h)
    · exact absurd h (hT.emb.ne_pole y)
    · exact .inr h
  refine ⟨⟨hE.comp hT.emb, ?_, ?_⟩, (far_pkc hm hg hx).comp hT.emb (far_stop hX), ?_, ?_⟩
  · rintro p hp (h | h)
    · have h1 := hT.emb.up hp
      have h2 : pkc s e m (ζ p) = (pk s m).chart (aff 1 x₀ (ζ p)) := pkc_eq hm hg hx (subset_closure h1)
      have h3 : aff 1 x₀ (ζ p) ∈ half := (Emb.aff one_pos x₀).up h1
      refine hS.last.disj _ h3 ?_
      rw [← h2]; exact h
    · have h1 := hY _ (hT.emb.maps (subset_closure hp)) h
      obtain ⟨y, -, rfl⟩ := hT.of_trace (subset_closure hp) h1
      exact realPt_not_half y hp
  · intro p hp hn h
    rcases closed_cases hp with h1 | h1 | ⟨y, rfl⟩
    · exact absurd h1 hn
    · rw [h1, Function.comp_apply, hT.emb.inf, hE.inf] at h
      obtain ⟨z, -, hz⟩ := h
      exact absurd hz (OnePoint.coe_ne_infty z)
    · rcases hreal y with h1 | ⟨z, h1⟩
      · right; rw [f2]; exact ⟨_, h1, rfl⟩
      · left
        rw [Function.comp_apply, h1, hch] at h ⊢
        by_cases hz : 0 < s.sign * (z + x₀)
        · rw [(pk_ray hm hg hz).1] at h
          exact absurd h (realPt_not_half _)
        · exact pocket_off hS (not_lt.1 hz)
  · rw [f1, hT.tip]; rfl
  · obtain ⟨S₁, hS₁, H⟩ := hX.heights k (wdOf_ordered k (hin k s w m) x₀)
    obtain ⟨S₂, hS₂, H₂⟩ := wdOf_heights hk ((stp_pocket hS.chord w k).add (hh k s)) x₀
    refine ⟨S₁ ∪ {y : ℝ | ∃ z ∈ S₂, ζ (realPt y) = realPt z}, hS₁.union (finite_pre hT.emb hS₂), fun y hy => ?_⟩
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and] at hy
    obtain ⟨H3, H4⟩ := H y hy.1
    rw [hrw]
    by_cases h1 : ζ (realPt y) ∈ a.path.trace
    · exact .inl ⟨by rw [f2]; exact ⟨_, h1, rfl⟩, H4 h1⟩
    · right
      obtain ⟨z, hz⟩ := (hreal y).resolve_left h1
      have h2 : z ∉ S₂ := fun h => hy.2 z h hz
      have h3 : pkc s e m (ζ (realPt y)) ∉ (a.path.map (pkc s e m)).trace := fun h =>
        h1 (hY _ (hT.emb.maps (realPt_mem y)) h)
      have h4 : (N7_3Fin.pushed (wdOf k (hin k s w m) x₀) a.toDrive.realDriver a.life.toNNReal).heights k y =
          (pk s m).pocketHeights w k (z + x₀) + hh k s := (H3 z hz (hz ▸ h1)).trans (H₂ z h2)
      generalize (N7_3Fin.pushed (wdOf k (hin k s w m) x₀) a.toDrive.realDriver a.life.toNNReal).heights k y = B at h4 ⊢
      have h0 : (pkc s e m ∘ ζ) (realPt y) = (pk s m).chart (realPt (z + x₀)) := by
        rw [Function.comp_apply, hz, hch]
      rw [Function.comp_apply] at h0
      rw [Function.comp_apply, h0]
      rw [h0] at h3
      unfold Pocket.pocketHeights at h4
      rw [pk_side hS] at h4
      by_cases h5 : 0 < s.sign * (z + x₀)
      · obtain ⟨h6, h7⟩ := pk_ray hm hg h5
        rw [ite_eq_left (show z + x₀ ∈ s.ray from h5)] at h4
        rw [h6] at h3 ⊢
        exact .inr ⟨h3, fun h => disjoint_left.1 hg.2.2 h ⟨_, h7, rfl⟩, _, rfl, h4⟩
      · rw [ite_eq_right (show z + x₀ ∉ s.ray from h5)] at h4
        exact .inl ⟨h3, pocket_off hS (not_lt.1 h5), h4⟩

/-- **The region beyond a stage and the first line drawn beyond it.** -/
theorem rgn_out (hk : 0 < k) {a : Stage} (hF : Fit s (oword k s w e) a) (hl : a.life ≠ ⊤) {y₁ : ℝ} {J : Finset ℝ}
    (hB : Byd k s w e a y₁ J) {o : ℝ} (hoy : s.sign * o ≤ s.sign * y₁)
    {m' : Curve} (hm : Line m') (hg : m' ∈ Gd s) {x₀ : ℝ} (hx : (pk s m').chart (realPt x₀) = realPt (-o)) :
    Rgn (phi s e a o ∘ pkc s (-o) m') ((m'.map (phi s e a o)).trace ∪ (a.path.map (aff 1 e)).trace) ∧
      Far s (phi s e a o ∘ pkc s (-o) m') ∧
      (phi s e a o ∘ pkc s (-o) m') (pt 0) = (a.path.map (aff 1 e)).finish ∧
      ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, Bdy k s w (m'.map (phi s e a o)) (a.path.map (aff 1 e))
        ((phi s e a o ∘ pkc s (-o) m') (realPt y))
        ((wdOf k (hin k s (wdOf k (hout k s (oword k s w e) a) o) m') x₀).heights k y) := by
  obtain ⟨x, hX, hrw, -⟩ := hF.stop_at (lt_top_iff_ne_top.2 hl)
  have hrch : rch s a = a.zipChart a.life.toNNReal := ite_eq_right hl
  have hT := hX.trav
  rw [← hrch] at hT hX
  have hE := pkc_emb hm hg hx
  have hP := emb_phi hB (e := e) o
  have hS := side1_pk hm hg
  obtain ⟨-, f1, f2⟩ := N7_3Fin.map_facts hT.walk.sub (Emb.aff one_pos e).cont
  obtain ⟨-, -, f3⟩ := N7_3Fin.map_facts hm.sub hP.cont
  have hch : ∀ y : ℝ, pkc s (-o) m' (realPt y) = (pk s m').chart (realPt (y + x₀)) := fun y => by
    rw [pkc_eq hm hg hx (realPt_mem y)]
    show (pk s m').chart (aff 1 x₀ (realPt y)) = _
    rw [aff_real]
  -- the two obstacles
  have hYm : ∀ p ∈ closure half, phi s e a o p ∈ (a.path.map (aff 1 e)).trace → rch s a (aff 1 o p) ∈ a.path.trace := by
    intro p hp h
    rw [f2] at h
    obtain ⟨q, hq, h'⟩ := h
    have h1 := (Emb.aff one_pos e).inj (hT.walk.sub hq)
      (hB.data.emb.maps ((Emb.aff one_pos o).maps hp)) h'
    rwa [← h1]
  have hMm : ∀ p ∈ closure half, phi s e a o p ∈ (m'.map (phi s e a o)).trace → p ∈ m'.trace := by
    intro p hp h
    rw [f3] at h
    obtain ⟨q, hq, h'⟩ := h
    rwa [← hP.inj (hm.sub hq) hp h']
  -- the points of the first line off the root are not on the piece
  have hsep : ∀ p ∈ m'.trace, p ≠ pt 0 → phi s e a o p ∉ (a.path.map (aff 1 e)).trace := by
    intro p hp hp0 h
    have h1 := hYm p (hm.sub hp) h
    have h2 := hT.of_trace ((Emb.aff one_pos o).maps (hm.sub hp)) h1
    rcases closed_cases (hm.sub hp) with h3 | h3 | ⟨v, rfl⟩
    · obtain ⟨y, -, h4⟩ := h2
      exact realPt_not_half y (h4 ▸ (Emb.aff one_pos o).up h3)
    · rw [h3, (Emb.aff one_pos o).inf, hB.data.emb.inf] at h1
      exact hX.pole_tr h1
    · have h4 : s.sign * v ≤ 0 := by
        by_contra hc
        exact disjoint_left.1 hg.2.2 hp ⟨v, not_le.1 hc, rfl⟩
      rcases h4.lt_or_eq with h5 | h5
      · rw [aff_real] at h1
        exact disjoint_left.1 hT.walk.off h1 (hB.data.off _ (by linarith [mul_add s.sign v o]))
      · exact hp0 (by rw [(mul_eq_zero.1 h5).resolve_left (sign_ne s), realPt_zero])
  have hreal : ∀ y : ℝ, rch s a (realPt y) ∈ a.path.trace ∨ ∃ z, rch s a (realPt y) = realPt z := by
    intro y
    rcases closed_cases (hT.emb.maps (realPt_mem y)) with h | h | h
    · exact .inl (hX.boundary (realPt_mem y) (realPt_not_half y) h)
    · exact absurd h (hT.emb.ne_pole y)
    · exact .inr h
  refine ⟨⟨hP.comp hE, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro p hp (h | h)
    · have h1 := hMm _ (hE.maps (subset_closure hp)) h
      have h3 : aff 1 x₀ p ∈ half := (Emb.aff one_pos x₀).up hp
      refine hS.last.disj _ h3 ?_
      have h2 : pkc s (-o) m' p = (pk s m').chart (aff 1 x₀ p) := pkc_eq hm hg hx (subset_closure hp)
      rwa [← h2]
    · have h1 := hYm _ (hE.maps (subset_closure hp)) h
      obtain ⟨y, -, h4⟩ := hT.of_trace ((Emb.aff one_pos o).maps (hE.maps (subset_closure hp))) h1
      exact realPt_not_half y (h4 ▸ (Emb.aff one_pos o).up (hE.up hp))
  · intro p hp hn h
    rcases closed_cases hp with h1 | h1 | ⟨y, rfl⟩
    · exact absurd h1 hn
    · rw [h1, Function.comp_apply, hE.inf, hP.inf] at h
      obtain ⟨z, -, hz⟩ := h
      exact absurd hz (OnePoint.coe_ne_infty z)
    · by_cases hz : 0 < s.sign * (y + x₀)
      · right
        rw [Function.comp_apply, hch, (pk_ray hm hg hz).1] at h ⊢
        have h1 : ∀ v, phi s e a o (realPt v) = aff 1 e (rch s a (realPt (v + o))) := fun v => by
          show aff 1 e (rch s a (aff 1 o (realPt v))) = _
          rw [aff_real]
        rw [h1] at h ⊢
        rcases hreal ((pk s m').atReal (y + x₀) + o) with h2 | ⟨z, h2⟩
        · rw [f2]; exact ⟨_, h2, rfl⟩
        · rw [h2, aff_real] at h; exact absurd h (realPt_not_half _)
      · left
        rw [f3, Function.comp_apply, hch]
        exact ⟨_, pocket_off hS (not_lt.1 hz), rfl⟩
  · have h1 : Far s (phi s e a o) :=
      (far_aff e).comp (hB.data.emb.comp (Emb.aff one_pos o)) ((far_stop hX).comp (Emb.aff one_pos o) (far_aff o))
    exact h1.comp hE (far_pkc hm hg hx)
  · have h1 : pkc s (-o) m' (pt 0) = realPt (-o) := by
      rw [← realPt_zero, hch, zero_add, hx]
    rw [Function.comp_apply, h1, f1, hT.tip]
    show aff 1 e (rch s a (aff 1 o (realPt (-o)))) = _
    rw [aff_real, neg_add_cancel, realPt_zero]
  · obtain ⟨S₁, hS₁, H⟩ := hB.hts
    set w' := wdOf k (hout k s (oword k s w e) a) o with hw'
    obtain ⟨S₂, hS₂, H₂⟩ := wdOf_heights hk ((stp_pocket hS.chord w' k).add (hh k s)) x₀
    obtain ⟨S₃, hS₃, H₃⟩ := wdOf_heights hk (hB.stp.add (-hh k s)) o
    obtain ⟨S₄, hS₄, H₄⟩ := oword_heights hk s w e
    -- exceptional points
    have hEc : Emb (rch s a ∘ aff 1 o ∘ pkc s (-o) m') := hB.data.emb.comp ((Emb.aff one_pos o).comp hE)
    refine ⟨S₂ ∪ {-x₀} ∪ {y : ℝ | ∃ z ∈ S₃ ∪ (fun z => z + o) ⁻¹' S₁, pkc s (-o) m' (realPt y) = realPt z} ∪
      {y : ℝ | ∃ z ∈ S₄, (rch s a ∘ aff 1 o ∘ pkc s (-o) m') (realPt y) = realPt z},
      ((hS₂.union (finite_singleton _)).union (finite_pre hE (hS₃.union (hS₁.preimage
        ((add_left_injective o).injOn))))).union (finite_pre hEc hS₄), fun y hy => ?_⟩
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, mem_singleton_iff] at hy
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hy
    have h4 : (wdOf k (hin k s w' m') x₀).heights k y = (pk s m').pocketHeights w' k (y + x₀) + hh k s := H₂ y g1
    generalize (wdOf k (hin k s w' m') x₀).heights k y = B at h4 ⊢
    have hq : (phi s e a o ∘ pkc s (-o) m') (realPt y) = phi s e a o ((pk s m').chart (realPt (y + x₀))) := by
      rw [Function.comp_apply, hch]
    rw [hq]
    unfold Pocket.pocketHeights at h4
    rw [pk_side hS] at h4
    by_cases h5 : 0 < s.sign * (y + x₀)
    · obtain ⟨h6, h7⟩ := pk_ray hm hg h5
      rw [ite_eq_left (show y + x₀ ∈ s.ray from h5)] at h4
      set v := (pk s m').atReal (y + x₀) with hv
      have h8 : pkc s (-o) m' (realPt y) = realPt v := by rw [hch, h6]
      have h9 := fun h => g3 v h h8
      have h10 : w'.heights k v = rht k s (oword k s w e) a (v + o) + -hh k s := H₃ v fun h => h9 (.inl h)
      have h11 : B = rht k s (oword k s w e) a (v + o) := by rw [h4, h10]; ring
      obtain ⟨H5, H6⟩ := H (v + o) fun h => h9 (.inr h)
      have hphi : phi s e a o (realPt v) = aff 1 e (rch s a (realPt (v + o))) := by
        show aff 1 e (rch s a (aff 1 o (realPt v))) = _
        rw [aff_real]
      rw [h6]
      by_cases h12 : rch s a (realPt (v + o)) ∈ a.path.trace
      · exact .inl ⟨by rw [hphi, f2]; exact ⟨_, h12, rfl⟩, h11.trans (H6 h12)⟩
      · obtain ⟨z, hz⟩ := (hreal (v + o)).resolve_left h12
        have h13 : z ∉ S₄ := fun h => g4 z h (by
          show rch s a (aff 1 o (pkc s (-o) m' (realPt y))) = _
          rw [h8, aff_real, hz])
        refine .inr (.inr ⟨fun h => h12 ?_, fun h => ?_, z + e, by rw [hphi, hz, aff_real],
          (h11.trans (H5 z hz (hz ▸ h12))).trans (H₄ z h13)⟩)
        · have := hYm _ (realPt_mem v) h
          rwa [aff_real] at this
        · exact disjoint_left.1 hg.2.2 (hMm _ (realPt_mem v) h) ⟨v, h7, rfl⟩
    · rw [ite_eq_right (show y + x₀ ∉ s.ray from h5)] at h4
      have h6 := pocket_off hS (not_lt.1 h5)
      refine .inr (.inl ⟨hsep _ h6 fun h => g2 ?_, by rw [f3]; exact ⟨_, h6, rfl⟩, h4⟩)
      have h7 : realPt (y + x₀) = realPt 0 := by
        refine hS.emb.inj (realPt_mem _) (realPt_mem _) ?_
        rw [h, realPt_zero, hS.ends.1]
      linarith [realPt_inj h7]

end IGBlueprint.Lib.N7_4Fin
