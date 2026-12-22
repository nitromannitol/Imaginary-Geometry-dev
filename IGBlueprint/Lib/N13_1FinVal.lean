import IGBlueprint.Lib.N13_1FinDn

/-!
# Node 13.1: the density in the two charts

`Dat`: the data word of a channel, as the word of a shape whose marks are fixed by the frame. `slF`, `flF`: the
products of the density as functions of a chart and a piece. They do not change when the charts are dilated, and
are continuous in the charts and the pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-- The word of a shape with marks fixed by the frame and partial sums at least `avoid k`. -/
structure Dat (F : SphereMap) (k : ℝ) (D : Word) (S : Shp) (σ : Vals S) : Prop where
  word : D = S.word σ
  ge : ∀ s j, avoid k ≤ σ s j
  fix : ∀ s j, F (realPt (S.posn s j)) = realPt (S.posn s j)

/-- The shape of the data of a channel. -/
def dS (p : Profile) (hp : p.valid) : Channel → Shp
  | none => shpP p hp
  | some _ => ⟨fun _ => 0, fun _ => Fin.elim0, fun _ i => i.elim0, fun _ i => i.elim0⟩

/-- The partial sums of the data of a channel. -/
def dV (p : Profile) (hp : p.valid) (k : ℝ) : ∀ G : Channel, Vals (dS p hp G)
  | none => valP p hp k abs
  | some _ => fun _ _ => avoid k

theorem dat {p : Profile} (hp : p.valid) (hw : p.one = none) (k : ℝ) {G : Channel} (hG : G.good) :
    Dat (fr G) k (G.data p k) (dS p hp G) (dV p hp k G) := by
  match G with
  | none => exact ⟨wordFor_eq hp abs, fun s j => protected_ge hp (.inl hw) j, fun _ _ => rfl⟩
  | some t =>
    refine ⟨?_, fun _ _ => le_rfl, fun s j => ?_⟩
    · show Word.adjacent _ _ = Word.mk _ _
      simp [Word.adjacent, Shp.side, dV, dS]
    · have h1 : (dS p hp (some t)).posn s j = 0 := by
        have : j = (0 : Fin (0 + 1)) := Subsingleton.elim (α := Fin 1) _ _
        rw [this]; rfl
      rw [h1]
      exact (fr_spec hG).zero

/-! ### The marks as points -/

/-- The marks of a side with their weights. -/
def lstA (D : Word) (s : Side) : List (Sph × ℝ) := (D.atSide s).map fun m => (realPt m.1, m.2)

/-- The marks of the opposite side read backwards, starting with the opening. -/
def lstB (D : Word) (s : Side) : List (Sph × ℝ) :=
  (pole, D.total s.opp) :: (D.atSide s.opp).reverse.map fun m => (realPt m.1, -m.2)

theorem map_get {α β : Type} (l : List α) (φ : α → β) : l.map φ = List.ofFn fun i => φ (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]; rfl

theorem atA_eq (D : Word) (f : SphereMap) (s : Side) :
    D.atA f s = List.ofFn fun i => (preMark f s ((lstA D s).get i).1, ((lstA D s).get i).2) := by
  rw [← map_get (lstA D s) fun q => (preMark f s q.1, q.2)]
  simp [Word.atA, lstA, Function.comp_def]

theorem atBoth_eq (D : Word) (f : SphereMap) (s : Side) :
    D.atBoth f s = List.ofFn fun i => (preMark f s ((lstB D s).get i).1, ((lstB D s).get i).2) := by
  rw [← map_get (lstB D s) fun q => (preMark f s q.1, q.2)]
  simp [Word.atBoth, lstB, Function.comp_def]

theorem IsPre.self {f : SphereMap} {s : Side} {z : Sph} {x : ℝ} (h : IsPre f s z x) :
    IsPre f s z (preMark f s z) := by rw [h.eq]; exact h

theorem real_half (x : ℝ) : realPt x ∉ half := fun h => by
  have := mem_half.1 h
  simp at this

/-- Every point of the list is a mark. -/
def Ok (f : SphereMap) (s : Side) (l : List (Sph × ℝ)) : Prop :=
  ∀ i : Fin l.length, IsPre f s (l.get i).1 (preMark f s (l.get i).1) ∧ (l.get i).1 ∉ half

theorem ok_of {f : SphereMap} {s : Side} {l : List (Sph × ℝ)}
    (h : ∀ q ∈ l, (∃ x, IsPre f s q.1 x) ∧ q.1 ∉ half) : Ok f s l := fun i => by
  obtain ⟨⟨x, hx⟩, h1⟩ := h _ (List.get_mem l i)
  exact ⟨hx.self, h1⟩

section Two

variable {F A B h₁ h₂ : SphereMap} {e : StubPair} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ}
variable {k : ℝ} {D : Word} {S : Shp} {σ : Vals S}

/-- The shape after the first cut. -/
def Two.S₁ (h : Two F e A B a b h₁ h₂ r₁ r₂) (S : Shp) : Shp := cutS S r₁ h.s₁.pos h.s₁.mono
/-- The shape after the two cuts. -/
def Two.S₂ (h : Two F e A B a b h₁ h₂ r₁ r₂) (S : Shp) : Shp := cutS (h.S₁ S).turn r₂ h.s₂.pos h.s₂.mono
/-- The partial sums after the first cut. -/
def Two.σ₁ (h : Two F e A B a b h₁ h₂ r₁ r₂) (σ : Vals S) : Vals (h.S₁ S) := cutW σ
/-- The partial sums after the two cuts. -/
def Two.σ₂ (h : Two F e A B a b h₁ h₂ r₁ r₂) (σ : Vals S) : Vals (h.S₂ S) := cutW (turnV (h.σ₁ σ))

theorem Two.σ₁_zero (h : Two F e A B a b h₁ h₂ r₁ r₂) (σ : Vals S) (s : Side) : h.σ₁ σ s 0 = 0 := rfl
theorem Two.σ₂_zero (h : Two F e A B a b h₁ h₂ r₁ r₂) (σ : Vals S) (s : Side) : h.σ₂ σ s 0 = 0 := rfl
theorem Two.σ₂_last (h : Two F e A B a b h₁ h₂ r₁ r₂) (σ : Vals S) (s : Side) :
    h.σ₂ σ s (Fin.last _) = 0 := by
  show cutV (turnV (h.σ₁ σ) s) (Fin.last ((h.S₁ S).turn.n s + 1)) = 0
  rw [← Fin.succ_last]
  show turnV (h.σ₁ σ) s (Fin.last _) = 0
  show h.σ₁ σ s.opp (Fin.rev (Fin.last _)) = 0
  rw [Fin.rev_last]; rfl

/-- **The word after the first segment.** -/
theorem Two.afterA (h : Two F e A B a b h₁ h₂ r₁ r₂) (hD : Dat F k D S σ) :
    D.afterA A = tl (h.S₁ S) (h.σ₁ σ) := by
  rw [hD.word]
  exact afterA_eq _ _ fun s j => by rw [← hD.fix s j]; exact (h.preA (S.posn_ray s j)).eq

/-- **The word between the segments.** -/
theorem Two.fromB (h : Two F e A B a b h₁ h₂ r₁ r₂) (hD : Dat F k D S σ) :
    D.fromB B = tl (h.S₂ S) (h.σ₂ σ) := by
  rw [hD.word]
  exact fromB_eq _ _ _ _ (fun s => (h.prePole s).eq) fun s j => by
    rw [← hD.fix s.opp j]; exact (h.preB (S.posn_ray s.opp j)).eq

theorem Two.okA (h : Two F e A B a b h₁ h₂ r₁ r₂) (hD : Dat F k D S σ) (s : Side) : Ok A s (lstA D s) := by
  refine ok_of fun q hq => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
  rw [hD.word, S.atSide, side_ofFn] at hm
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hm
  have h1 := h.preA (S.posn_ray s j)
  rw [hD.fix s j] at h1
  exact ⟨⟨_, h1⟩, real_half _⟩

theorem Two.okB (h : Two F e A B a b h₁ h₂ r₁ r₂) (hD : Dat F k D S σ) (s : Side) : Ok B s (lstB D s) := by
  refine ok_of fun q hq => ?_
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨⟨_, h.prePole s⟩, pole_half⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
  rw [List.mem_reverse, hD.word, S.atSide, side_ofFn] at hm
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hm
  have h1 := h.preB (S.posn_ray s.opp j)
  rw [hD.fix s.opp j] at h1
  exact ⟨⟨_, h1⟩, real_half _⟩

theorem atA_side (D : Word) (f : SphereMap) (s : Side) : (D.afterA f).atSide s = D.atA f s := by cases s <;> rfl
theorem atBoth_side (D : Word) (f : SphereMap) (s : Side) : (D.fromB f).atSide s = D.atBoth f s := by
  cases s <;> rfl

/-- **The powers of the first chart.** -/
theorem Two.slit (h : Two F e A B a b h₁ h₂ r₁ r₂) (hD : Dat F k D S σ) (s : Side) {c : Curve} (hc : Middle c) :
    slitPower k (D.atA A s) c = Real.exp (-resE k c ((h.S₁ S).x s) (h.σ₁ σ s)) := by
  rw [← atA_side, h.afterA hD, tl_side]
  exact slit_exp (nrm_of_middle hc s) ((h.S₁ S).mem s)

/-- **The full factor of the second chart.** -/
theorem Two.full (h : Two F e A B a b h₁ h₂ r₁ r₂) (hD : Dat F k D S σ) (s : Side) {c : Curve} (hc : Middle c) :
    fullF k (D.atBoth B s) c =
      Real.exp (lamE k c ((h.S₂ S).x s) (h.σ₂ σ s) + upsE k c s ((h.S₂ S).x s) (h.σ₂ σ s)) := by
  rw [← atBoth_side, h.fromB hD, tl_side]
  exact full_exp (nrm_of_middle hc s) ((h.S₂ S).mem s) ((h.S₂ S).mono s) (h.σ₂_zero σ s) (h.σ₂_last σ s)

theorem Two.monoB (h : Two F e A B a b h₁ h₂ r₁ r₂) (hD : Dat F k D S σ) (s : Side) :
    StrictMono fun i => |preMark B s ((lstB D s).get i).1| := by
  have h1 : (D.atBoth B s).Pairwise fun u v => |u.1| < |v.1| := by
    rw [← atBoth_side, h.fromB hD, tl_side, List.pairwise_ofFn]
    exact fun i j hij => (h.S₂ S).mono s hij
  rw [atBoth_eq, List.pairwise_ofFn] at h1
  exact fun i j hij => h1 hij

end Two

/-- The products of the first chart. -/
def slF (D : Word) (k : ℝ) (A : SphereMap) (y : Curve) : ℝ :=
  slitPower k (D.atA A .left) y * slitPower k (D.atA A .right) y

/-- The products of the second chart. -/
def flF (D : Word) (k : ℝ) (B : SphereMap) (c : Curve) : ℝ :=
  fullF k (D.atBoth B .left) c * fullF k (D.atBoth B .right) c

theorem W_eq (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) (x : Curve) :
    G.W p k e x = G.tilt p k x * slF (G.data p k) k (G.chartA e) (G.fromA e x) := by
  show G.tilt p k x * slitPower k ((G.data p k).atA (G.chartA e) .left) (G.fromA e x) *
    slitPower k ((G.data p k).atA (G.chartA e) .right) (G.fromA e x) = _
  unfold slF; ring

theorem density_eq' (G : Channel) (p : Profile) (k : ℝ) (e : StubPair) (x : Curve) :
    G.density p k e x = G.W p k e x * flF (G.data p k) k (G.chartB e) (G.betweenStubs e x) := by
  show G.W p k e x * fullF k ((G.data p k).atBoth (G.chartB e) .left) (G.betweenStubs e x) *
    fullF k ((G.data p k).atBoth (G.chartB e) .right) (G.betweenStubs e x) = _
  unfold flF; ring

variable {k : ℝ} {D : Word}

theorem slit_scale {f g : SphereMap} {s : Side} (hO : Ok f s (lstA D s)) {a : ℝ} (ha : 0 < a)
    (hg : EqOn g (f ∘ aff a 0) (closure half)) {y : Curve} (hy : Middle y) :
    slitPower k (D.atA g s) (y.map (aff a⁻¹ 0)) = slitPower k (D.atA f s) y := by
  rw [atA_eq, atA_eq]
  simp only [fun i => ((hO i).1.scale ha hg).eq]
  exact slit_dil (inv_pos.2 ha) hy (fun i => (hO i).1.mem) _

theorem full_scale {f g : SphereMap} {s : Side} (hO : Ok f s (lstB D s)) {a : ℝ} (ha : 0 < a)
    (hg : EqOn g (f ∘ aff a 0) (closure half)) {y : Curve} (hy : Middle y) :
    fullF k (D.atBoth g s) (y.map (aff a⁻¹ 0)) = fullF k (D.atBoth f s) y := by
  rw [atBoth_eq, atBoth_eq]
  simp only [fun i => ((hO i).1.scale ha hg).eq]
  exact full_dil (inv_pos.2 ha) hy (fun i => (hO i).1.mem) _

/-- **The products do not depend on the scale of the charts.** -/
theorem slF_scale {A A' : SphereMap} (hA : ∀ s, Ok A s (lstA D s)) {α : ℝ} (hα : 0 < α)
    (eA : EqOn A' (A ∘ aff α 0) (closure half)) {y : Curve} (hy : Middle y) :
    slF D k A' (y.map (aff α⁻¹ 0)) = slF D k A y := by
  unfold slF
  rw [slit_scale (hA _) hα eA hy, slit_scale (hA _) hα eA hy]

theorem flF_scale {B B' : SphereMap} (hB : ∀ s, Ok B s (lstB D s)) {β : ℝ} (hβ : 0 < β)
    (eB : EqOn B' (B ∘ aff β 0) (closure half)) {c : Curve} (hc : Middle c) :
    flF D k B' (c.map (aff β⁻¹ 0)) = flF D k B c := by
  unfold flF
  rw [full_scale (hB _) hβ eB hc, full_scale (hB _) hβ eB hc]

/-- **The products are continuous.** -/
theorem prod_lim {A B : ℕ → SphereMap} {A' B' : SphereMap} (hA : ∀ n s, Ok (A n) s (lstA D s))
    (hB : ∀ n s, Ok (B n) s (lstB D s)) (hA' : ∀ s, Ok A' s (lstA D s)) (hB' : ∀ s, Ok B' s (lstB D s))
    (hm : ∀ s, StrictMono fun i => |preMark B' s ((lstB D s).get i).1|)
    (cA : N8_1Fin.CC A A') (cB : N8_1Fin.CC B B') (a0 : A' (pt 0) ∈ half) (a1 : A' pole = pole)
    (hAp : ∀ s, ∀ i, ((lstA D s).get i).1 ≠ pole) (b0 : B' (pt 0) ∈ half) (b1 : B' pole ∈ half)
    {y c : ℕ → Curve} {y' c' : Curve} (hy : ∀ n, Middle (y n)) (hc : ∀ n, Middle (c n)) (hy' : Middle y')
    (hc' : Middle c') (ly : Tendsto y atTop (𝓝 y')) (lc : Tendsto c atTop (𝓝 c')) :
    Tendsto (fun n => slF D k (A n) (y n)) atTop (𝓝 (slF D k A' y')) ∧
      Tendsto (fun n => flF D k (B n) (c n)) atTop (𝓝 (flF D k B' c')) := by
  have s1 : ∀ s, Tendsto (fun n => slitPower k (D.atA (A n) s) (y n)) atTop (𝓝 (slitPower k (D.atA A' s) y')) :=
    fun s => by
      simp only [atA_eq]
      refine slit_tend (s := s) ly hy hy' (fun n i => (hA n s i).1.mem) (fun i => (hA' s i).1.mem) (fun i => ?_) _
      refine IsPre.lim (fun n => (hA n s i).1) (hA' s i).1 cA ?_ ?_
      · intro h; exact (hA' s i).2 (h ▸ a0)
      · rw [a1]; exact (hAp s i).symm
  have s2 : ∀ s, Tendsto (fun n => fullF k (D.atBoth (B n) s) (c n)) atTop (𝓝 (fullF k (D.atBoth B' s) c')) :=
    fun s => by
      simp only [atBoth_eq]
      refine full_tend (s := s) lc hc hc' (fun n i => (hB n s i).1.mem) (fun i => (hB' s i).1.mem) (fun i => ?_)
        (hm s) _
      refine IsPre.lim (fun n => (hB n s i).1) (hB' s i).1 cB ?_ ?_
      · intro h; exact (hB' s i).2 (h ▸ b0)
      · intro h; exact (hB' s i).2 (h ▸ b1)
  exact ⟨(s1 .left).mul (s1 .right), (s2 .left).mul (s2 .right)⟩

end IGBlueprint.Lib.N13_1Fin
