import IGBlueprint.Lib.N62_6FinFrm
import IGBlueprint.Lib.N62_6FinGen
import IGBlueprint.Lib.N62_6FinLin

/-!
# Node 62.6: the genuine contacts in a frame

`frame_genuine`: the line `c` of `g`, seen from its root `ξ`, touches a genuine point, and its image runs along the line `V` of `h` up to there. The
lines from the points of a dense set of roots catch both, so the agreement goes on.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good contacts)

variable {k φ : ℝ} {Ψ : SphereMap} {F : ℂ → ℂ} {A : ℂ → ℝ} {O : Set ℂ} {σ : Side} {g h : HField}

/-- The frame map seen from the roots. -/
def mvd (Ψ : SphereMap) (ξ v : ℝ) : SphereMap := translate (-(v:ℂ)) ∘ Ψ ∘ translate (ξ:ℂ)

/-- The real function of the frame seen from the roots. -/
def mvr (F : ℂ → ℂ) (ξ v x : ℝ) : ℝ := (F ((ξ + x : ℝ) : ℂ)).re - v

theorem trn_real (ξ x : ℝ) : translate (ξ:ℂ) (realPt x) = realPt (ξ + x) := by
  show pt ((x:ℂ) + (ξ:ℂ)) = pt ((ξ + x : ℝ):ℂ)
  push_cast; rw [add_comm]

theorem trn_real' (ξ x : ℝ) : translate (-(ξ:ℂ)) (realPt x) = realPt (x - ξ) := by
  show pt ((x:ℂ) + -(ξ:ℂ)) = pt ((x - ξ : ℝ):ℂ)
  push_cast; rw [sub_eq_add_neg]

theorem simple_trn {c : Curve} (hc : c.Simple) (x : ℂ) : (c.map (translate x)).Simple := by
  obtain ⟨κ, h⟩ := exists_mv hc x
  intro a ha b hb e
  obtain ⟨u, hu, rfl⟩ := h.surj ha
  obtain ⟨v, hv, rfl⟩ := h.surj hb
  rw [h.run u hu, h.run v hv] at e
  rw [hc hu hv (N5_2L.translate_injective _ e)]

/-- `Right` for the contacts at the points of `N` which are isolated from the left. -/
def Rgt (c : Curve) (N : ℝ → Prop) : Prop :=
  ∀ (τ : Side) (s y : ℝ), s ∈ Ioo (0:ℝ) 1 → c.run s = realPt y → 0 < τ.sign * y → N y → (∃ s' < s, ∀ r ∈ Ioo s' s, ∀ z : ℝ, c.run r ≠ realPt z) → Right τ c s

theorem hdat_trn (ξ y ρ : ℝ) : translate (-(ξ:ℂ)) '' (pt '' hdat y ρ) = pt '' hdat (y - ξ) ρ := by
  ext p; constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w + -(ξ:ℂ), ⟨by simpa using hw.1, ?_⟩, rfl⟩
    have : w + -(ξ:ℂ) - ((y - ξ : ℝ):ℂ) = w - y := by push_cast; ring
    rw [this]; exact hw.2
  · rintro ⟨w, hw, rfl⟩
    refine ⟨pt (w + ξ), ⟨w + ξ, ⟨by simpa using hw.1, ?_⟩, rfl⟩, congrArg pt (by ring : w + ξ + -(ξ:ℂ) = w)⟩
    have : w + (ξ:ℂ) - y = w - ((y - ξ : ℝ):ℂ) := by push_cast; ring
    rw [this]; exact hw.2

theorem closure_half_im {p : Sph} (hp : p ∈ closure half) (hp' : p ≠ pole) : ∃ z : ℂ, 0 ≤ z.im ∧ p = pt z := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp'
  | coe z => exact ⟨z, N10_8Fin.mem_closed.1 hp, rfl⟩

theorem hdat_nhds {y ρ : ℝ} (hρ : 0 < ρ) : pt '' hdat y ρ ∈ 𝓝[closure half] (realPt y) := by
  have h1 : pt '' ball (y:ℂ) ρ ∈ 𝓝 (realPt y) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hρ, rfl⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with p hp hp'
  obtain ⟨w, hw, rfl⟩ := hp
  exact ⟨w, ⟨N10_8Fin.mem_closed.1 hp', (mem_ball_iff_norm.1 hw).le⟩, rfl⟩

namespace Frame

/-- A half-disk at a genuine point. -/
theorem room (Fr : Frame k Ψ F A O σ g h) {y : ℝ} (hy : (y:ℂ) ∈ O) (h0 : 0 < σ.sign * y) :
    ∃ R > 0, ball (y:ℂ) R ⊆ O ∧ ∀ u : ℝ, (u:ℂ) ∈ ball (y:ℂ) R → 0 < σ.sign * u := by
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 Fr.op _ hy
  refine ⟨min r (σ.sign*y), lt_min hr h0, (ball_subset_ball (min_le_left _ _)).trans h1, fun u hu => ?_⟩
  rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hu
  have h2 := abs_lt.1 (hu.trans_le (min_le_right _ _))
  cases σ <;> simp only [Side.sign] at h2 h0 ⊢ <;> linarith [h2.1, h2.2]

/-- The frame is increasing on the genuine points near `y`. -/
theorem mono (Fr : Frame k Ψ F A O σ g h) {y R : ℝ} (hR : 0 < R) (hb : ball (y:ℂ) R ⊆ O) (hs : ∀ u : ℝ, (u:ℂ) ∈ ball (y:ℂ) R → 0 < σ.sign * u) :
    StrictMonoOn (fun x : ℝ => (F (x:ℂ)).re) (Ioo (y - R) (y + R)) ∧ ContinuousOn (fun x : ℝ => (F (x:ℂ)).re) (Ioo (y - R) (y + R)) := by
  have hmem : ∀ x ∈ Ioo (y-R) (y+R), (x:ℂ) ∈ ball (y:ℂ) R := fun x hx => by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  refine ⟨?_, Complex.continuous_re.comp_continuousOn (Fr.cont.comp Complex.continuous_ofReal.continuousOn fun x hx => ⟨(Complex.ofReal_im x).ge, hb (hmem x hx)⟩)⟩
  obtain ⟨L', θ', M, h1⟩ := Fr.match_at (φ := 0) hR hb hs
  have S5 : N5_2Fin.Sym 1 L' := ⟨one_pos, M.sym'.hol, M.sym'.inj, fun x hx => by
    rw [M.sym'.real (abs_lt.1 hx), Complex.ofReal_im], fun z hz h => M.sym'.maps ⟨h, hz⟩, M.sym'.zero⟩
  intro a ha b hb' hab
  have key : ∀ x ∈ Ioo (y-R) (y+R), |(x-y)/R| < 1 ∧ y + R*((x-y)/R) = x := fun x hx => by
    refine ⟨?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hR, div_lt_one hR, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨a1, a2⟩ := key a ha
  obtain ⟨b1, b2⟩ := key b hb'
  have e1 := (h1 _ a1).1
  have e2 := (h1 _ b1).1
  rw [a2] at e1; rw [b2] at e2
  have h3 := S5.strictMono a1 b1 (div_lt_div_of_pos_right (by linarith : a - y < b - y) hR)
  show (F (a:ℂ)).re < (F (b:ℂ)).re
  rw [← e1, ← e2]
  have h4 : (L' (((a-y)/R : ℝ):ℂ)).re < (L' (((b-y)/R : ℝ):ℂ)).re := h3
  linarith

end Frame

/-- **The agreement goes on at a genuine contact.** -/
theorem frame_genuine {U : Set (Word × (Curve × HField))} (hU : Marked k U) (Fr : Frame k Ψ F A O σ g h) {b e : Steps} {ξ v : ℝ}
    (hc : Good (chd b k ξ φ g)) (hV : Good (chd e k v φ h)) {s t y : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hsy : (chd b k ξ φ g).run s = realPt (y - ξ)) (hy : (y:ℂ) ∈ O) (h0 : 0 < σ.sign * y) (hyξ : y ≠ ξ)
    (hord : (y < ξ → (F y).re < v) ∧ (ξ < y → v < (F y).re))
    (hin : ∀ r ∈ Icc 0 s, translate (ξ:ℂ) ((chd b k ξ φ g).run r) ∈ pt '' ({z | 0 ≤ z.im} ∩ O))
    (hL : Lk (mvd Ψ ξ v ∘ (chd b k ξ φ g).run) (chd e k v φ h).run 0 0 s t)
    (hdense : ∀ a b' : ℝ, a < b' → Ioo a b' ⊆ {x | (x:ℂ) ∈ O ∧ 0 < σ.sign * x} → ∃ x ∈ Ioo a b', x ≠ ξ → (F x).re ≠ v →
      Pair ξ x (chd b k ξ φ g) ((b.line k x φ g).map (translate (-(ξ:ℂ)))) ∧ Pair v (F x).re (chd e k v φ h) ((e.line k (F x).re φ h).map (translate (-(v:ℂ)))) ∧
      (b.word k x φ, (chd b k x φ g, mvf k x φ g)) ∈ U ∧ (e.word k (F x).re φ, (chd e k (F x).re φ h, mvf k (F x).re φ h)) ∈ U)
    (r1 : Rgt (chd b k ξ φ g) fun x => ((ξ + x : ℝ):ℂ) ∈ O ∧ 0 < σ.sign * (ξ + x)) (r2 : Rgt (chd e k v φ h) fun x => ∃ y : ℝ, (y:ℂ) ∈ O ∧ 0 < σ.sign * y ∧ v + x = (F y).re) :
    ∃ e' ∈ Ioo s 1, ∃ v' < 1, Lk (mvd Ψ ξ v ∘ (chd b k ξ φ g).run) (chd e k v φ h).run s t e' v' := by
  set c := chd b k ξ φ g with hcd
  set V := chd e k v φ h with hVd
  obtain ⟨R, hR, hb, hsg⟩ := Fr.room hy h0
  obtain ⟨m1, m2⟩ := Fr.mono hR hb hsg
  have hR9 : 0 < 9/10*R := by linarith
  have hmem : ∀ x ∈ Ioo (y-R) (y+R), (x:ℂ) ∈ ball (y:ℂ) R := fun x hx => by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hyI : y ∈ Ioo (y-R) (y+R) := ⟨by linarith, by linarith⟩
  have hball : ∀ w ∈ hdat y (9/10*R), w ∈ {z : ℂ | 0 ≤ z.im} ∩ O := fun w hw => ⟨hw.1, hb (by rw [mem_ball_iff_norm]; linarith [hw.2])⟩
  have hψ : ∀ w ∈ {z : ℂ | 0 ≤ z.im} ∩ O, mvd Ψ ξ v (translate (-(ξ:ℂ)) (pt w)) = translate (-(v:ℂ)) (pt (F w)) := fun w hw => by
    show translate _ (Ψ (translate (ξ:ℂ) (translate (-(ξ:ℂ)) (pt w)))) = _
    rw [trn_forth, Fr.val w hw.2 hw.1]
  have hψ' : ∀ p ∈ pt '' ({z : ℂ | 0 ≤ z.im} ∩ O), ∀ q, translate (ξ:ℂ) q = p → mvd Ψ ξ v q = translate (-(v:ℂ)) (pt (F (value p))) := by
    rintro _ ⟨w, hw, rfl⟩ q hq
    have : q = translate (-(ξ:ℂ)) (pt w) := by rw [← hq, trn_back]
    rw [this, hψ w hw]; rfl
  set Z : Set Sph := translate (-(ξ:ℂ)) '' (pt '' hdat y (9/10*R)) with hZ
  -- the frame map as a function on the sphere
  have hGc : ContinuousOn (fun q => mvd Ψ ξ v q) (translate (ξ:ℂ) ⁻¹' (pt '' ({z : ℂ | 0 ≤ z.im} ∩ O))) := by
    have h1 : ContinuousOn (fun q => translate (-(v:ℂ)) (pt (F (value (translate (ξ:ℂ) q))))) (translate (ξ:ℂ) ⁻¹' (pt '' ({z : ℂ | 0 ≤ z.im} ∩ O))) := by
      refine (N5_2.continuous_translate _).comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn ?_)
      refine Fr.cont.comp (t := {z : ℂ | 0 ≤ z.im} ∩ O) ?_ ?_
      · rintro q ⟨w, hw, hq⟩
        have h2 : ContinuousAt value (translate (ξ:ℂ) q) := N4_5.continuousAt_value (by rw [← hq]; exact OnePoint.coe_ne_infty _)
        exact (h2.comp (N5_2.continuous_translate _).continuousAt).continuousWithinAt
      · rintro q ⟨w, hw, hq⟩
        show value (translate (ξ:ℂ) q) ∈ _
        rw [← hq]; exact hw
    exact h1.congr fun q hq => hψ' _ hq q rfl
  have hGi : InjOn (fun q => mvd Ψ ξ v q) (translate (ξ:ℂ) ⁻¹' (pt '' ({z : ℂ | 0 ≤ z.im} ∩ O))) := by
    rintro q ⟨w, hw, hq⟩ q' ⟨w', hw', hq'⟩ e1
    have e2 : translate (-(v:ℂ)) (pt (F w)) = translate (-(v:ℂ)) (pt (F w')) := by
      have a1 := hψ' _ ⟨w, hw, hq⟩ q rfl
      have a2 := hψ' _ ⟨w', hw', hq'⟩ q' rfl
      rw [← hq] at a1; rw [← hq'] at a2
      exact a1.symm.trans (e1.trans a2)
    have e3 := Fr.inj hw hw' (OnePoint.coe_injective (N5_2L.translate_injective _ e2))
    subst e3
    exact N5_2L.translate_injective _ (hq.symm.trans hq')
  have hZs : Z ⊆ translate (ξ:ℂ) ⁻¹' (pt '' ({z : ℂ | 0 ≤ z.im} ∩ O)) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    show translate (ξ:ℂ) (translate (-(ξ:ℂ)) (pt w)) ∈ pt '' ({z : ℂ | 0 ≤ z.im} ∩ O)
    rw [trn_forth]; exact ⟨w, hball w hw, rfl⟩
  have hcs : MapsTo c.run (Icc 0 s) (translate (ξ:ℂ) ⁻¹' (pt '' ({z : ℂ | 0 ≤ z.im} ∩ O))) := fun r hr => hin r hr
  have hfin : ∀ q ∈ translate (ξ:ℂ) ⁻¹' (pt '' ({z : ℂ | 0 ≤ z.im} ∩ O)), mvd Ψ ξ v q ≠ pole := fun q hq => by
    rw [hψ' _ hq q rfl]; exact OnePoint.coe_ne_infty _
  -- the side of the contact
  obtain ⟨τ, hτ⟩ : ∃ τ : Side, 0 < τ.sign * (y - ξ) := by
    rcases lt_or_gt_of_ne hyξ with h1 | h1
    · exact ⟨.left, by show 0 < (-1:ℝ) * (y - ξ); linarith⟩
    · exact ⟨.right, by show 0 < (1:ℝ) * (y - ξ); linarith⟩
  have hfy : mvr F ξ v (y - ξ) = (F y).re - v := by unfold mvr; rw [add_sub_cancel]
  have hτ' : 0 < τ.sign * mvr F ξ v (y - ξ) := by
    rw [hfy]
    cases τ <;> simp only [Side.sign] at hτ ⊢
    · linarith [hord.1 (by linarith)]
    · linarith [hord.2 (by linarith)]
  set J : Set ℝ := Ioo (y - ξ - R/100) (y - ξ + R/100) with hJd
  have hJ : J ∈ 𝓝 (y - ξ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hJI : ∀ x ∈ J, ξ + x ∈ Ioo (y-R) (y+R) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfc : ContinuousOn (mvr F ξ v) J := (m2.comp (by fun_prop : ContinuousOn (fun x : ℝ => ξ + x) J) hJI).sub continuousOn_const
  have hfm : StrictMonoOn (mvr F ξ v) J := fun a ha b hb hab => sub_lt_sub_right (m1 (hJI a ha) (hJI b hb) (by linarith)) _
  have him : ∀ x : ℝ, (x:ℂ) ∈ O → 0 < σ.sign * x → pt (F x) = realPt (F x).re := fun x h1 h2 =>
    congrArg pt (Complex.ext (by simp) (by simpa using Fr.real x h1 h2))
  have hψy : mvd Ψ ξ v (realPt (y - ξ)) = realPt (mvr F ξ v (y - ξ)) := by
    rw [hfy, ← trn_real', ← trn_real', ← him y hy h0]
    exact hψ y ⟨(Complex.ofReal_im y).ge, hy⟩
  have hVt : V.run t = realPt (mvr F ξ v (y - ξ)) := by rw [← hL.top, ← hψy, ← hsy]; rfl
  refine genuine_step (σ := τ) (Z := Z) (f := mvr F ξ v) (J := J) hc hV hs ht hsy hτ hτ' hJ (hfc.continuousAt hJ) hfm hψy
    (by rw [hZ, hdat_trn]; exact hdat_nhds hR9) (hGc.mono hZs) (hGi.mono hZs) ?_ (hGc.comp (run_c c).continuousOn hcs)
    (hGi.comp (hc.1.mono (Icc_subset_Icc le_rfl hs.2.le)) hcs) hL ?_ ?_
  · rintro ⟨q, hq, e1⟩; exact hfin q (hZs hq) e1
  · -- the catching lines
    intro a b' hab hsub
    obtain ⟨x, hx, hP⟩ : ∃ x ∈ Ioo a b', x ≠ 0 ∧ mvr F ξ v x ≠ 0 ∧ (Pair ξ (ξ+x) c ((b.line k (ξ+x) φ g).map (translate (-(ξ:ℂ)))) ∧
        Pair v (F ((ξ+x:ℝ):ℂ)).re V ((e.line k (F ((ξ+x:ℝ):ℂ)).re φ h).map (translate (-(v:ℂ)))) ∧
        (b.word k (ξ+x) φ, (chd b k (ξ+x) φ g, mvf k (ξ+x) φ g)) ∈ U ∧
        (e.word k (F ((ξ+x:ℝ):ℂ)).re φ, (chd e k (F ((ξ+x:ℝ):ℂ)).re φ h, mvf k (F ((ξ+x:ℝ):ℂ)).re φ h)) ∈ U) := by
      -- a shorter interval off the two exceptional points
      obtain ⟨a₁, b₁, h1, h2, h3⟩ : ∃ a₁ b₁, a₁ < b₁ ∧ Ioo a₁ b₁ ⊆ Ioo a b' ∧ ∀ x ∈ Ioo a₁ b₁, x ≠ 0 ∧ mvr F ξ v x ≠ 0 := by
        have hfin' : ({x | x = 0} ∪ {x ∈ J | mvr F ξ v x = 0}).Finite := by
          refine (finite_singleton (0:ℝ)).union (Set.Subsingleton.finite ?_)
          intro p hp q hq; exact hfm.injOn hp.1 hq.1 (hp.2.trans hq.2.symm)
        have hop : IsOpen (Ioo a b' \ ({x | x = 0} ∪ {x ∈ J | mvr F ξ v x = 0})) := isOpen_Ioo.sdiff hfin'.isClosed
        obtain ⟨x₀, hx₀⟩ : (Ioo a b' \ ({x | x = 0} ∪ {x ∈ J | mvr F ξ v x = 0})).Nonempty := ((Ioo_infinite hab).sdiff hfin').nonempty
        obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 hop x₀ hx₀
        rw [Real.ball_eq_Ioo] at h4
        refine ⟨x₀ - ε, x₀ + ε, by linarith, fun x hx => (h4 hx).1, fun x hx => ⟨fun e1 => (h4 hx).2 (Or.inl e1), fun e1 => (h4 hx).2 (Or.inr ⟨hsub (h4 hx).1, e1⟩)⟩⟩
      obtain ⟨x, hx, hP⟩ := hdense (ξ + a₁) (ξ + b₁) (by linarith) (fun x hx => by
        have h5 := hJI _ (hsub (h2 (show x - ξ ∈ Ioo a₁ b₁ from ⟨by linarith [hx.1], by linarith [hx.2]⟩)))
        rw [add_sub_cancel] at h5
        exact ⟨hb (hmem x h5), hsg x (hmem x h5)⟩)
      have hx' : x - ξ ∈ Ioo a₁ b₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨h6, h7⟩ := h3 _ hx'
      refine ⟨x - ξ, h2 hx', h6, h7, ?_⟩
      unfold mvr at h7
      rw [add_sub_cancel] at h7 ⊢
      exact hP (sub_ne_zero.1 h6) (sub_ne_zero.1 h7)
    obtain ⟨x0, f0, P1, P2, M1, M2⟩ := hP
    have hxJ := hsub hx
    have g1 : (chd b k (ξ+x) φ g).Simple := (hU.2.1 _ M1).1.simple
    have g2 : (chd e k (F ((ξ+x:ℝ):ℂ)).re φ h).Simple := (hU.2.1 _ M2).1.simple
    have l1 : (b.line k (ξ+x) φ g).Simple := simple_trn g1 _
    have l2 : (e.line k (F ((ξ+x:ℝ):ℂ)).re φ h).Simple := simple_trn g2 _
    have l3 : (e.line k (F ((ξ+x:ℝ):ℂ)).re φ h).run 1 = pole := by
      obtain ⟨κ, hκ⟩ := exists_mv l2 (-(v:ℂ))
      have h1 := hκ.run 1 h11
      rw [hκ.one, P2.last] at h1
      exact N5_2L.translate_injective _ (h1.symm.trans (show pole = translate (-(v:ℂ)) pole from rfl))
    have e1 : ξ + x - ξ = x := by ring
    have hK := keeps_abs (φ := φ) hU Fr hR hb hsg (b := b) (d := e) (ξ := ξ+x) (v := (F ((ξ+x:ℝ):ℂ)).re) (by
      rw [abs_le]; constructor <;> linarith [hxJ.1, hxJ.2]) rfl M1 M2 (by rw [l3]; rintro ⟨w, -, e2⟩; exact OnePoint.coe_ne_infty _ e2)
    refine ⟨x, hx, _, _, ⟨?_, ?_, P1.upper, P1.simple, P1.last, ?_, P1.agrees,
      P2.off (sub_ne_zero.1 f0), P2.start, P2.upper, P2.simple, P2.last, P2.meets, P2.agrees, keeps_move l1 l2 ξ v hK⟩⟩
    · have h1 := P1.off (by simpa using x0); rwa [e1] at h1
    · have h1 := P1.start; rwa [e1] at h1
    · have h1 := P1.meets; rwa [e1] at h1
  · -- the contacts near the point
    by_cases hiso : ∃ s' < s, ∀ r ∈ Ioo s' s, ∀ z : ℝ, c.run r ≠ realPt z
    · right
      refine ⟨r1 τ s _ hs hsy hτ (by show ((ξ + (y - ξ) : ℝ):ℂ) ∈ O ∧ 0 < σ.sign * (ξ + (y - ξ)); rw [add_sub_cancel]; exact ⟨hy, h0⟩) hiso, r2 τ t _ ht hVt hτ' ⟨y, hy, h0, by rw [hfy]; ring⟩ ?_⟩
      obtain ⟨s', hs', h1⟩ := hiso
      have cψ : ContinuousOn (mvd Ψ ξ v ∘ c.run) (Icc 0 s) := hGc.comp (run_c c).continuousOn hcs
      have iψ : InjOn (mvd Ψ ξ v ∘ c.run) (Icc 0 s) := hGi.comp (hc.1.mono (Icc_subset_Icc le_rfl hs.2.le)) hcs
      set s'' := max s' 0 with hs''
      have hs1 : s'' ∈ Icc 0 s := ⟨le_max_right _ _, max_le hs'.le hs.1.le⟩
      have hs2 : s'' < s := max_lt hs' hs.1
      obtain ⟨t', ht', -, h2⟩ := hL.cut cψ iψ (run_c V).continuousOn (hV.1.mono (Icc_subset_Icc le_rfl ht.2.le)) hs1
      have htt : t' < t := by
        refine lt_of_le_of_ne ht'.2 fun e1 => ?_
        have h3 := h2.bot
        rw [e1, ← hL.top] at h3
        exact hs2.ne (iψ hs1 ⟨hs.1.le, le_rfl⟩ h3)
      refine ⟨t', htt, fun r hr z e1 => ?_⟩
      obtain ⟨p, hp, e2⟩ := h2.image.superset ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
      have hp0 : p ∈ Icc 0 s := ⟨hs1.1.trans hp.1, hp.2⟩
      have hps : p < s := by
        refine lt_of_le_of_ne hp.2 fun e3 => ?_
        rw [e3, hL.top] at e2
        exact hr.2.ne (hV.1 ⟨ht'.1.trans hr.1.le, hr.2.le.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ e2.symm)
      have hps' : s'' < p := by
        refine lt_of_le_of_ne hp.1 fun e3 => ?_
        rw [← e3, h2.bot] at e2
        exact hr.1.ne (hV.1 ⟨ht'.1, htt.le.trans ht.2.le⟩ ⟨ht'.1.trans hr.1.le, hr.2.le.trans ht.2.le⟩ e2)
      obtain ⟨w, hw, e3⟩ := hin p hp0
      have hw0 : 0 < w.im := lt_of_le_of_ne hw.1 fun e4 => by
        refine h1 p ⟨(le_max_left _ _).trans_lt hps', hps⟩ (w.re - ξ) ?_
        rw [← trn_real', show realPt w.re = pt w from congrArg pt (Complex.ext (by simp) (by simpa using e4)), e3, trn_back]
      have h5 := hψ' _ ⟨w, hw, rfl⟩ (c.run p) e3.symm
      have h6 := e2.symm.trans h5
      rw [e1] at h6
      have h7 : (z:ℂ) = F w + -(v:ℂ) := OnePoint.coe_injective h6
      have h8 := congrArg Complex.im h7
      have h9 := Fr.up w hw.2 hw0
      simp at h8; linarith
    · left
      intro ε hε
      push Not at hiso
      have h1 : ∀ᶠ r in 𝓝 s, c.run r ∈ pt '' {w : ℂ | 0 < τ.sign * w.re} := by
        refine (run_c c).continuousAt.preimage_mem_nhds ((OnePoint.isOpenEmbedding_coe.isOpenMap _
          (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))).mem_nhds ?_)
        rw [hsy]; exact ⟨((y - ξ : ℝ):ℂ), by show 0 < τ.sign * (((y - ξ : ℝ):ℂ)).re; rwa [Complex.ofReal_re], rfl⟩
      obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
      obtain ⟨r, hr, z, hz⟩ := hiso (max (max (s - ε) (s - δ)) 0) (max_lt (max_lt (by linarith) (by linarith)) hs.1)
      have b1 := (le_max_left (max (s - ε) (s - δ)) 0).trans_lt hr.1
      have b2 := (le_max_right (max (s - ε) (s - δ)) 0).trans_lt hr.1
      refine ⟨r, ⟨(le_max_left _ _).trans_lt b1, hr.2⟩, ⟨b2.le, hr.2.le.trans hs.2.le⟩, ?_⟩
      obtain ⟨w, hw, e1⟩ := h2 (y := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right (s - ε) (s - δ)).trans_lt b1, hr.2])
      show c.run r ∈ N5_3Fin.shore τ
      rw [hz] at e1 ⊢
      have e2 : w = (z:ℂ) := OnePoint.coe_injective e1
      refine subset_closure ⟨z, ?_, rfl⟩
      have hw' : 0 < τ.sign * w.re := hw
      rw [e2, Complex.ofReal_re] at hw'; exact hw'

end IGBlueprint.Lib.N62_6Fin
