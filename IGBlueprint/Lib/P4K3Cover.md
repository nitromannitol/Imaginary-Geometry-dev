# `cover_shared`: the argument in words

`cover_shared` is the covering lemma for a **boundary** line: before each stretch of the line from
`x ∈ ℝ` which stays in the open half plane `H`, one interior ray from a dense point starts near the
beginning of the stretch and then follows the line. The print states the interior case and says that
the boundary case goes by the same argument. Here `0 < κ < 4`.

Notation: `η` is the line, `r < u < v` are times with `η[r, v] ⊂ H`, and `O` is a neighbourhood of
`η(r)`. Since `η(0) = x` lies on `ℝ`, necessarily `r > 0`.

## The argument (node 43.1, with 27.3 and 28.3)

1. **Move the start to 0.** The word of the data at `x` is the word at `0` of the data moved by `x`.
   Translation is used as the chart, so the interior rays are those of the given field.
2. **Forget the start on `ℝ`.** It is enough to treat rational times. Take a rational `T < r` with
   `η[T, v] ⊂ H` and restart the line at `T`. By the domain Markov property the rest of the line,
   mapped from the remaining domain to `H`, is a chord from the tip. Its force points are away from the
   new start: there is no mark at the opening, and the word is again admissible.
3. **Touches of `ℝ`.** Touches before `T` are part of the past, hence part of the boundary after the
   restart. Since the line is simple and `η[T, v] ⊂ H`, the new chord does not meet the new boundary
   between `T` and `v`. Nothing is claimed about stretches which meet `ℝ`.
4. **Compare with the chord without forces.** In a cap at the tip which stays away from the other
   marks, the chord and its field are absolutely continuous with respect to the chord without forces and
   its field.
5. **The chord without forces.** It is read as the continuation of a stopped interior flow line. There
   the short helpers (27.3) apply: a ray from a dense point starts near the beginning of a fresh
   interval, merges with the line and follows it. The code of a stopped ray is a function of the field
   in a window, so the statement passes back through steps 4 and 2.
6. **All stretches.** The claim holds almost surely for all rational stretches and all basic open sets
   at once; continuity and simplicity of the line give it for all `r < u < v` and `O`.

## Where this differs from the interior case

* **Start on `ℝ`.** The forces at the start are never used near the stretch: step 2 moves the start to
  an interior time.
* **Touches of `ℝ`.** They only cut the line into excursions; each stretch lies in one of them.
* **First hit of the ray on `ℝ`.** An interior ray is compared only up to its exit from a window inside
  `H`, that is, before it first meets `ℝ`. This is why the conclusion says `Iic t₂ ⊆ ray.I`. Nothing
  is claimed or used about the ray at or after that hit.

## From curves to times (this file)

Node 43.1 gives an identity of curves: a short curve `d` in `O ∩ H`, followed by `η[s, v]` with
`s ∈ (r, u)`, is a beginning of the ray's curve, up to reparametrisation. The rays need not be simple.
Since the arc `η[s, v]` is simple, the matching of the two curves gives times `t₁ < t₂` of the ray with
the ray in `O` up to `t₁`, and an increasing continuous change of time from `[t₁, t₂]` onto `[s, v]`
along which the ray is the line.
