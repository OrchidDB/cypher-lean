/-!
# IRI reference resolution (RFC 3986, section 5.2)
-/

namespace CypherLean.Sparql.Iri

structure Parts where
  scheme : Option String
  authority : Option String
  path : String
  query : Option String
  fragment : Option String
  deriving Inhabited

def split (s : String) : Parts := Id.run do
  let cs := s.toList
  -- scheme
  let schemeChars := cs.takeWhile (fun c => c != ':' && c != '/' && c != '?' && c != '#')
  let (scheme, rest) :=
    if !schemeChars.isEmpty && (cs.drop schemeChars.length).head? == some ':' &&
       (schemeChars.head?.map Char.isAlpha).getD false then
      (some (String.mk schemeChars), cs.drop (schemeChars.length + 1))
    else (none, cs)
  let (authority, rest) :=
    if rest.take 2 == ['/', '/'] then
      let a := (rest.drop 2).takeWhile (fun c => c != '/' && c != '?' && c != '#')
      (some (String.mk a), rest.drop (2 + a.length))
    else (none, rest)
  let path := rest.takeWhile (fun c => c != '?' && c != '#')
  let rest := rest.drop path.length
  let (query, rest) :=
    if rest.head? == some '?' then
      let q := (rest.drop 1).takeWhile (· != '#')
      (some (String.mk q), rest.drop (1 + q.length))
    else (none, rest)
  let fragment := if rest.head? == some '#' then some (String.mk (rest.drop 1)) else none
  { scheme, authority, path := String.mk path, query, fragment }

partial def removeDots (input : String) : String := Id.run do
  let mut inp := input
  let mut out : List String := []  -- segments, reversed, each starting with "/" (or not, for first)
  while !inp.isEmpty do
    if inp.startsWith "../" then inp := inp.drop 3
    else if inp.startsWith "./" then inp := inp.drop 2
    else if inp.startsWith "/./" then inp := "/" ++ inp.drop 3
    else if inp == "/." then inp := "/"
    else if inp.startsWith "/../" then
      inp := "/" ++ inp.drop 4
      out := out.drop 1
    else if inp == "/.." then
      inp := "/"
      out := out.drop 1
    else if inp == "." || inp == ".." then inp := ""
    else
      let start := if inp.startsWith "/" then 1 else 0
      let seg := (inp.drop start).takeWhile (· != '/')
      let piece := inp.take (start + seg.length)
      out := piece :: out
      inp := inp.drop (start + seg.length)
  return String.join out.reverse

def merge (base : Parts) (refPath : String) : String :=
  if base.authority.isSome && base.path.isEmpty then "/" ++ refPath
  else
    let bp := base.path.toList
    let idx := bp.reverse.findIdx? (· == '/')
    match idx with
    | some i => String.mk (bp.take (bp.length - i)) ++ refPath
    | none => refPath

def recompose (p : Parts) : String :=
  (match p.scheme with | some s => s ++ ":" | none => "") ++
  (match p.authority with | some a => "//" ++ a | none => "") ++
  p.path ++
  (match p.query with | some q => "?" ++ q | none => "") ++
  (match p.fragment with | some f => "#" ++ f | none => "")

def resolve (base ref : String) : String :=
  let r := split ref
  -- absolute IRIs are taken as written (no normalization)
  if base.isEmpty || r.scheme.isSome then ref else
  let b := split base
  let t : Parts :=
    if r.scheme.isSome then { r with path := removeDots r.path }
    else if r.authority.isSome then { r with scheme := b.scheme, path := removeDots r.path }
    else if r.path.isEmpty then
      { scheme := b.scheme, authority := b.authority, path := b.path,
        query := if r.query.isSome then r.query else b.query, fragment := r.fragment }
    else if r.path.startsWith "/" then
      { scheme := b.scheme, authority := b.authority, path := removeDots r.path, query := r.query, fragment := r.fragment }
    else
      { scheme := b.scheme, authority := b.authority, path := removeDots (merge b r.path),
        query := r.query, fragment := r.fragment }
  recompose t

end CypherLean.Sparql.Iri
