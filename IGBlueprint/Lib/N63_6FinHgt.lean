import IGBlueprint.Lib.N63_6FinSym
import IGBlueprint.Lib.N62_7FinWrd
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N63_6FinWin

/-!
# Node 63.6: the heights and the fields of the chords in common charts

`last_heights`, `inter_heights`: heights of the slits which agree in common charts give heights of the words which agree, also after
the change of target. `shift_field`: the same for the fields and a common height.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (viewed_valid slit_valid width_pos intermediate_valid target_real Slit)
open IGBlueprint.Lib.N5_2Fin (limR)

/-- `f` runs through its value at `u` from the right as its argument does. -/
def Rt (f : ℝ → ℝ) (u : ℝ) : Prop := Tendsto f (𝓝[>] u) (𝓝[>] (f u))

/-- Off its marks a word has the height of its data on the right. -/
theorem right_height {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) {f : ℝ → ℝ} {u : ℝ} (hf : Rt f u)
    (hy : f u ∉ (b.word k 0 0).marks) :
    ∀ᶠ v in 𝓝[>] u, f v ∉ b.changes ∧ (b.word k 0 0).heights k (f u) = b.value (f v) := by
  have h1 := N5_2Fin.word_heights hk hb 0 0 hy
  rw [add_zero, zero_mul, add_zero] at h1
  filter_upwards [hf.eventually (N5_2Fin.eventually_limR hb (f u))] with v h6
  exact ⟨h6.1, by rw [h1, h6.2]⟩

theorem Sym.rt {L θ : ℂ → ℂ} (S : Sym L θ) {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : Rt (fun x : ℝ => (L x).re) u := by
  have hc : ContinuousAt (fun x : ℝ => (L x).re) u :=
    Complex.continuous_re.continuousAt.comp ((S.deriv_at (real_ball hu)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu.2] with v hv
  exact S.mono hu ⟨hu.1.trans hv.1, hv.2⟩ hv.1

/-- The change of target keeps the order on each side of the far corner. -/
theorem flip_rt {r x : ℝ} (hr : 0 < r) (hx : x ≠ -r) : Rt (fun x => r*x/(x+r)) x := by
  have h0 : x + r ≠ 0 := fun h => hx (by linarith)
  have hc : ContinuousAt (fun x => r*x/(x+r)) x := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) h0
  refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have h1 : ∀ᶠ v in 𝓝[>] x, 0 < (v + r) * (x + r) := by
    have h2 : ContinuousAt (fun v => (v + r) * (x + r)) x := by fun_prop
    exact (h2.tendsto.eventually (lt_mem_nhds (mul_self_pos.2 h0))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with v hv hxv
  show r*x/(x+r) < r*v/(v+r)
  have hv0 : v + r ≠ 0 := fun h => by rw [h, zero_mul] at hv; exact lt_irrefl _ hv
  have : r*v/(v+r) - r*x/(x+r) = r*r*(v-x)/((v+r)*(x+r)) := by field_simp; ring
  have h3 : 0 < r*r*(v-x)/((v+r)*(x+r)) := div_pos (mul_pos (mul_pos hr hr) (by linarith [show x < v from hxv])) hv
  linarith

theorem Rt.comp {f g : ℝ → ℝ} {u : ℝ} (hf : Rt f (g u)) (hg : Rt g u) : Rt (f ∘ g) u := Tendsto.comp hf hg

/-- The value of the retargeted data. -/
theorem inter_value (k : ℝ) (b : Steps) {r x : ℝ} (hr : 0 < r) (hx : x ≠ -r) :
    (Arrival.intermediate k r b).value (r*x/(x+r)) = b.value x - (if x < -r then period k else 0) ∧
      (r*x/(x+r) ∉ (Arrival.intermediate k r b).changes → x ∉ b.changes) := by
  have h0 : x + r ≠ 0 := fun h => hx (by linarith)
  have h1 : r*x/(x+r) ≠ r := fun h => by
    rw [div_eq_iff h0] at h; nlinarith
  have h2 : r * (r*x/(x+r)) / (r - r*x/(x+r)) = x := by
    have : r - r*x/(x+r) = r*r/(x+r) := by field_simp; ring
    rw [this]; field_simp
  have h3 : r < r*x/(x+r) ↔ x < -r := by
    have h4 : r*x/(x+r) - r = -(r*r)/(x+r) := by field_simp; ring
    constructor
    · intro h
      by_contra hn
      have h5 : 0 < x + r := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have : -(r*r)/(x+r) < 0 := div_neg_of_neg_of_pos (by nlinarith) h5
      linarith
    · intro h
      have : 0 < -(r*r)/(x+r) := div_pos_of_neg_of_neg (by nlinarith) (by linarith)
      linarith
  refine ⟨?_, fun h h4 => h ?_⟩
  · show b.value (value (targetMap (-r) (realPt _))).re - (if r < _ then period k else 0) = _
    rw [target_real h1, h2]
    simp only [h3]
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hx, h4⟩, rfl⟩)

section

variable {k : ℝ} {b b' : Steps} {φ θ φ' θ' : ℂ → ℂ}

/-- The hypothesis on the heights. -/
def Hgt (b b' : Steps) (φ φ' : ℂ → ℂ) : Prop :=
  ∀ u ∈ Ioo (-1 : ℝ) 1, (φ u).re ∉ b.changes → (φ' u).re ∉ b'.changes → b.value (φ u).re = b'.value (φ' u).re

theorem Hgt.add (h : Hgt b b' φ φ') (t : ℝ) : Hgt (b.withHeight t) (b'.withHeight t) φ φ' := fun u hu h1 h2 => by
  show b.value _ + t = b'.value _ + t
  rw [h u hu h1 h2]

/-- **The heights of the last chords.** -/
theorem last_heights (hk : 0 < k) (S : Sym φ θ) (S' : Sym φ' θ') (hb : b.valid) (hb' : b'.valid) (h : Hgt b b' φ φ')
    {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (h1 : (φ u).re ∉ (b.word k 0 0).marks) (h2 : (φ' u).re ∉ (b'.word k 0 0).marks) :
    (b.word k 0 0).heights k (φ u).re = (b'.word k 0 0).heights k (φ' u).re := by
  obtain ⟨v, ⟨⟨h3, h4⟩, h5, h6⟩, h7⟩ := (((right_height hk hb (S.rt hu) h1).and (right_height hk hb' (S'.rt hu) h2)).and
    (Ioo_mem_nhdsGT hu.2)).exists
  have h8 := h v ⟨hu.1.trans h7.1, h7.2⟩ h3 h5
  exact h4.trans (h8.trans h6.symm)

/-- **The heights of the chords to the far corner.** -/
theorem inter_heights (hk : 0 < k) (S : Sym φ θ) (S' : Sym φ' θ') (hb : b.valid) (hb' : b'.valid) (h : Hgt b b' φ φ')
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hc : ∃ c ∈ Ioo (-1 : ℝ) 0, φ c = (-r : ℝ) ∧ φ' c = (-s : ℝ))
    {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (n1 : (φ u).re ≠ -r) (n2 : (φ' u).re ≠ -s)
    (h1 : r*(φ u).re/((φ u).re+r) ∉ ((Arrival.intermediate k r b).word k 0 0).marks)
    (h2 : s*(φ' u).re/((φ' u).re+s) ∉ ((Arrival.intermediate k s b').word k 0 0).marks) :
    ((Arrival.intermediate k r b).word k 0 0).heights k (r*(φ u).re/((φ u).re+r)) =
      ((Arrival.intermediate k s b').word k 0 0).heights k (s*(φ' u).re/((φ' u).re+s)) := by
  obtain ⟨c, hc, e1, e2⟩ := hc
  have hc' : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1, by linarith [hc.2]⟩
  have q1 := right_height (f := (fun x => r*x/(x+r)) ∘ fun x : ℝ => (φ x).re) hk (intermediate_valid hb k hr) ((flip_rt hr n1).comp (S.rt hu)) h1
  have q2 := right_height (f := (fun x => s*x/(x+s)) ∘ fun x : ℝ => (φ' x).re) hk (intermediate_valid hb' k hs) ((flip_rt hs n2).comp (S'.rt hu)) h2
  have q3 : ∀ᶠ v in 𝓝[>] u, v ≠ c :=
    by
    rcases lt_or_ge u c with h | h
    · filter_upwards [Ioo_mem_nhdsGT h] with v hv using hv.2.ne
    · filter_upwards [self_mem_nhdsWithin] with v hv using (lt_of_le_of_lt h hv).ne'
  obtain ⟨v, ⟨⟨⟨h3, h4⟩, h5, h6⟩, h8⟩, h7⟩ := (((q1.and q2).and q3).and (Ioo_mem_nhdsGT hu.2)).exists
  have hv : v ∈ Ioo (-1:ℝ) 1 := ⟨hu.1.trans h7.1, h7.2⟩
  have a1 : (φ v).re < -r ↔ v < c := by
    have := S.mono.lt_iff_lt hv hc'
    simp only [e1, Complex.ofReal_re] at this; exact this
  have a2 : (φ' v).re < -s ↔ v < c := by
    have := S'.mono.lt_iff_lt hv hc'
    simp only [e2, Complex.ofReal_re] at this; exact this
  have b1 : (φ v).re ≠ -r := fun e => h8 (S.mono.injOn hv hc' (by simp only [e1, Complex.ofReal_re]; exact e))
  have b2 : (φ' v).re ≠ -s := fun e => h8 (S'.mono.injOn hv hc' (by simp only [e2, Complex.ofReal_re]; exact e))
  obtain ⟨g1, g2⟩ := inter_value k b hr b1
  obtain ⟨g3, g4⟩ := inter_value k b' hs b2
  refine h4.trans (Eq.trans ?_ h6.symm)
  show (Arrival.intermediate k r b).value (r*(φ v).re/((φ v).re+r)) = (Arrival.intermediate k s b').value (s*(φ' v).re/((φ' v).re+s))
  rw [g1, g3, h v hv (g2 h3) (g4 h5)]
  simp only [a1, a2]

/-- **A common height keeps the agreement of the fields.** -/
theorem shift_field (S : Sym φ θ) (S' : Sym φ' θ') {f f' : HField}
    (h : coordField (hCap 1) φ (fun u => (θ u).im) (chi k) f = coordField (hCap 1) φ' (fun u => (θ' u).im) (chi k) f') (c : ℝ) :
    coordField (hCap 1) φ (fun u => (θ u).im) (chi k) (shift f c) =
      coordField (hCap 1) φ' (fun u => (θ' u).im) (chi k) (shift f' c) := by
  have key : ∀ {φ θ : ℂ → ℂ}, Sym φ θ → ∀ f : HField, coordField (hCap 1) φ (fun u => (θ u).im) (chi k) (shift f c) =
      shift (coordField (hCap 1) φ (fun u => (θ u).im) (chi k) f) c := by
    intro φ θ S f
    have hs : points (hCap 1) ⊆ ball (0:ℂ) 1 := by rw [cap_points]; exact inter_subset_right
    have hm : MapsTo φ (points (hCap 1)) (points hWin) := by
      rw [cap_points]
      have : points hWin = H := rfl
      rw [this]; exact S.maps
    have h1 := N21_2Fin.pullAdd_shift (S.hol.mono hs) (S.inj.mono hs) hm
      (g := fun z => -chi k * (θ z).im) (g' := fun z => -chi k * (θ z).im)
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (S.thol.continuousOn.mono hs))) c 0
      (fun z _ => by simp) f
    rw [sub_zero] at h1
    exact h1
  rw [key S, key S', h]

end

end IGBlueprint.Lib.N63_6Fin
