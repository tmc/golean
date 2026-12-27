// Package leanlex masks comments and literals in Lean source for heuristic checks.
package leanlex

import (
	"strings"
	"unicode/utf8"
)

// Mask preserves byte offsets and line breaks. Keep strings when matching wire literals.
func Mask(src string, keepStrings bool) string {
	b := []byte(src)
	erase := func(i, j int) {
		for k := i; k < j; k++ {
			if b[k] != '\n' {
				b[k] = ' '
			}
		}
	}
	var scan func(int, int) int
	scan = func(i, depth int) int {
		for i < len(src) {
			start := i
			switch {
			case depth > 0 && src[i] == '{':
				depth++
				i++
			case depth > 0 && src[i] == '}':
				depth--
				i++
				if depth == 0 {
					return i
				}
			case strings.HasPrefix(src[i:], "--"):
				for i < len(src) && src[i] != '\n' {
					i++
				}
				erase(start, i)
			case strings.HasPrefix(src[i:], "/-"):
				i += 2
				for depth := 1; i < len(src) && depth > 0; {
					switch {
					case strings.HasPrefix(src[i:], "/-"):
						depth++
						i += 2
					case strings.HasPrefix(src[i:], "-/"):
						depth--
						i += 2
					default:
						i++
					}
				}
				erase(start, i)
			case strings.HasPrefix(src[i:], "«"):
				j := strings.Index(src[i:], "»")
				if j < 0 {
					i++
					continue
				}
				i += j + len("»")
				// Retain a single identifier for declaration matching.
				if !keepStrings {
					for k := start; k < i; k++ {
						if b[k] != '\n' {
							b[k] = '_'
						}
					}
				}
			case src[i] == '\'':
				i++
				if i < len(src) && src[i] == '\\' {
					i++
				}
				_, size := utf8.DecodeRuneInString(src[i:])
				if i+size < len(src) && src[i+size] == '\'' {
					i += size + 1
					erase(start, i)
				} else {
					i = start + 1
				}
			case src[i] == '"' || src[i] == 'r':
				j := i
				raw := src[i] == 'r'
				if raw {
					j++
					for j < len(src) && src[j] == '#' {
						j++
					}
					if j >= len(src) || src[j] != '"' {
						i++
						continue
					}
				}
				i = j + 1
				if raw {
					end := "\"" + src[start+1:j]
					k := strings.Index(src[i:], end)
					if k < 0 {
						i = len(src)
					} else {
						i += k + len(end)
					}
				} else {
					for i < len(src) {
						if j > 0 && src[j-1] == '!' && src[i] == '{' {
							if i+1 < len(src) && src[i+1] == '{' {
								i += 2
								continue
							}
							if !keepStrings {
								erase(start, i+1)
							}
							i = scan(i+1, 1)
							start = i
							continue
						}
						c := src[i]
						i++
						if c == '"' {
							break
						}
						if c == '\\' && i < len(src) {
							i++
						}
					}
				}
				if !keepStrings {
					erase(start, i)
				}
			default:
				i++
			}
		}
		return i
	}
	scan(0, 0)
	return string(b)
}
